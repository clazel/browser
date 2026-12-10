//! The JIT at run time (jit.md items J.10 and J.11): compile a function,
//! translate it for this machine's instruction set, validate the blob, map it
//! into an executable code region, and enter it at an op boundary of the
//! interpreter, through `clazel-js-vm`'s [`Tier`] hook.
//!
//! Plain safe Rust, not verified. The order of events for every blob is the
//! plan's: the back end's translation ([`crate::cfemit::emit_cf_blob`] on
//! x86-64, [`crate::a64::cfemit::emit_cf_blob`] on A64, each proven to emit
//! only blobs its validator accepts), then **the validator**
//! (`clazel_codecheck`'s `validate`), and only if it accepts, the write into
//! the region and a [`Validated`] entry for [`clazel_sys::enter`]. Nothing is
//! executable that the validator has not accepted.
//!
//! # The frame and the heap
//!
//! The code's memory is five LIR regions (the front end's modelling choice 1
//! and `front::propspec`'s modelling choice 11): region 0 is the frame;
//! region 1 the VM's object table and region 2 its slot store
//! (`clazel_js_vm::heap::PropStore`, the VM's own storage, lent for the run
//! through [`TierFrame::props`]); region 3 a copy of the running function's
//! inline-cache table, two words per site, which the code only reads; region
//! 4 the call cache (see "Calls"). The host copies the frame's slots into a
//! buffer it owns, enters with the buffer as region 0 and the frame base `0`
//! in local 0, and copies the slots back only when the code left through an
//! exit it knows (a stop, a call or a handler's exit, with the `pc` in local
//! [`fnemit::PC_LOCAL`]). On any other exit (a bounds check, the dispatch's
//! default) nothing is copied back, the interpreter runs from where it was,
//! and the function is not entered again: what the code did to the frame is
//! discarded. A `SetProp` it ran before such an exit has written the slot
//! store already, and that write is **not** undone: the property keeps the
//! value the compiled `SetProp` stored. `front::propproofs` proves that a
//! lowering never leaves through a bounds check from a related state, so
//! this case is not expected; the fault counter ([`JitStats::faults`]) would
//! show it.
//! The copy is a translation the plan does not want ("the JIT's frames are
//! the interpreter's frames"); handing the VM's own slots over needs the
//! value type's layout fixed (`repr(transparent)`), a later change.
//!
//! # Loops
//!
//! Compiled code takes a `Loop` back-edge itself while its fuel local
//! ([`fnemit::FUEL_LOCAL`]) is non-zero (`fnspec`'s modelling choice 10).
//! The host enters with the smaller of [`FUEL_PER_ENTRY`] and the VM's
//! [`TierFrame::back_edge_budget`] (zero when the `Terminator` is set), and
//! reports the back-edges taken, which the VM charges to its step budget as
//! its own `Loop` would. So an endless loop in compiled code returns to the
//! interpreter at least every [`FUEL_PER_ENTRY`] turns, and the interpreter's
//! `Loop` checks the `Terminator` there.
//!
//! # Calls
//!
//! Region 4 is the call cache (`front::callspec`, modelling choice 20):
//! whether the code may call ([`TierFrame::may_call`]), the frame base, and
//! one entry per `Call` op from the VM's cache ([`TierFrame::call_entries`]).
//! Region 0 is the frame and the slots after it the VM lends
//! ([`clazel_js_vm::interp::TIER_CALL_ROOM`]); entries stay empty when there
//! is no room there for a callee's 16 slots. A compiled `Call` that hits
//! writes the callee's frame in those slots and exits with
//! [`fnemit::CALL_CODE`]; the host checks that local 0 moved to the end of
//! the running frame, copies the frame back and reports the call
//! ([`TierRan::call`]), and the VM enters the callee. When the VM lets the
//! code call, its fuel is one less than the step budget, so the call is
//! always within the budget the interpreter would have.
//!
//! # Modes
//!
//! [`Mode::On`] compiles a function after
//! [`crate::tier::DEFAULT_ENTRY_THRESHOLD`] entries or
//! [`crate::tier::DEFAULT_BACK_EDGE_THRESHOLD`] back-edges; [`Mode::Always`]
//! (the "forced on" of jit.md's exit criterion 4) at its first op. The JIT-off
//! mode is no tier at all.
//!
//! # What is not here yet
//!
//! - The code cache's budget and eviction ([`crate::cache`],
//!   [`crate::governor`]) are not wired in: the region is a bump allocator of
//!   [`REGION_BYTES`] (or [`Jit::with_region_bytes`]), and when it is full
//!   nothing more is compiled; nothing is evicted.
//! - The Windows code process and the Linux code writer of J.0(b): on Linux
//!   and Windows the region is created and mapped in this process (fine for a
//!   process with no sandbox, such as the Test262 runner; the renderer needs
//!   the writer on the other side).

use crate::front::fnemit::{self, Compiled};
use clazel_js_heap::value::Value;
use clazel_js_vm::interp::{Tier, TierFrame, TierRan};
use clazel_sys::{CODE_START, CodeError, CodeRegion, Context, Validated};
use std::collections::HashMap;

#[cfg(target_os = "linux")]
use clazel_sys::linux::code as os;
#[cfg(target_os = "windows")]
use clazel_sys::windows::code as os;

/// The size of the code region a [`Jit`] maps (its code budget).
pub const REGION_BYTES: usize = 16 << 20;

/// The first context word of the frame slots (`spec::frame_off` / 8).
const FRAME_WORD: usize = 33;

/// The most `Loop` back-edges one entry into compiled code may take
/// (`fnspec`'s modelling choice 10): then the code stops at the next one,
/// the interpreter's `Loop` checks the `Terminator` and the step budget, and
/// the code is entered again. It bounds how long a `Terminator` waits.
pub const FUEL_PER_ENTRY: u64 = 1 << 16;

/// When functions are compiled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// After the tiering thresholds.
    On,
    /// At the first op of every function (jit.md's `--jit=always`).
    Always,
}

/// What the JIT knows about one function.
enum FnState {
    /// Compiled, validated and mapped: entered at `entry`.
    Ready {
        compiled: Compiled,
        entry: Validated,
    },
    /// Not compiled (too large, refused, the region is full, or a fault):
    /// the interpreter runs it.
    Never,
}

/// Counters, for tests and measurement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct JitStats {
    /// Functions compiled and mapped.
    pub compiled: u64,
    /// Functions the front end or a back end refused.
    pub refused: u64,
    /// Blobs the validator refused (never expected: the back ends are
    /// proven to emit only accepted blobs).
    pub invalid: u64,
    /// Functions left to the interpreter because the code region was full
    /// (or could not be mapped).
    pub full: u64,
    /// Entries into compiled code.
    pub entries: u64,
    /// Ops compiled code completed before it exited (the `pc` it reached
    /// minus the one it was entered at, summed: forward jumps count their
    /// distance, and back-edges nothing).
    pub ops_run: u64,
    /// `Loop` back-edges compiled code took.
    pub back_edges: u64,
    /// Calls compiled code made (`front::callspec`).
    pub calls: u64,
    /// Runs discarded because the code left through an exit it should not
    /// have (a failed bounds check, a bad resume index).
    pub faults: u64,
}

/// The mapped code region, per OS.
struct Region {
    code: CodeRegion,
    #[cfg(any(target_os = "linux", target_os = "windows"))]
    writer: os::CodeWriter,
    #[cfg(any(target_os = "linux", target_os = "windows"))]
    _shared: os::SharedCode,
    next: usize,
}

/// The baseline JIT, as a [`Tier`] of `clazel-js-vm`.
pub struct Jit {
    mode: Mode,
    region_bytes: usize,
    region: Option<Region>,
    region_failed: bool,
    fns: HashMap<u32, FnState>,
    buf: Vec<u64>,
    ics: Vec<u64>,
    calls: Vec<u64>,
    stats: JitStats,
}

impl std::fmt::Debug for Jit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Jit")
            .field("mode", &self.mode)
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

impl Jit {
    /// A JIT that has compiled nothing yet; the region is mapped at the first
    /// compilation.
    #[must_use]
    pub fn new(mode: Mode) -> Jit {
        Jit::with_region_bytes(mode, REGION_BYTES)
    }

    /// As [`Jit::new`], with a code region of `bytes` instead of
    /// [`REGION_BYTES`]: when it is full, functions stay in the interpreter.
    #[must_use]
    pub fn with_region_bytes(mode: Mode, bytes: usize) -> Jit {
        Jit {
            mode,
            region_bytes: bytes,
            region: None,
            region_failed: false,
            fns: HashMap::new(),
            buf: Vec::new(),
            ics: Vec::new(),
            calls: Vec::new(),
            stats: JitStats::default(),
        }
    }

    /// The counters so far.
    #[must_use]
    pub fn stats(&self) -> JitStats {
        self.stats
    }

    fn region(&mut self) -> Option<&mut Region> {
        if self.region.is_none() && !self.region_failed {
            match new_region(self.region_bytes) {
                Ok(r) => self.region = Some(r),
                Err(_) => self.region_failed = true,
            }
        }
        self.region.as_mut()
    }

    /// Compile, translate, validate and map `at`'s function.
    fn compile(&mut self, at: &TierFrame<'_>) -> FnState {
        let konst = |k: u32| at.konst(k).map(Value::bits);
        let frame = 4u64
            .saturating_add(u64::from(at.function.nparams))
            .saturating_add(u64::from(at.function.nregs));
        let Some(compiled) = fnemit::compile(&at.function.instrs, frame, &konst) else {
            self.stats.refused = self.stats.refused.saturating_add(1);
            return FnState::Never;
        };
        let Some(blob) = translate(&compiled.body) else {
            self.stats.refused = self.stats.refused.saturating_add(1);
            return FnState::Never;
        };
        if !validate(&blob) {
            self.stats.invalid = self.stats.invalid.saturating_add(1);
            return FnState::Never;
        }
        let placed = self.region().and_then(|r| r.place(&blob));
        let Some(offset) = placed else {
            self.stats.full = self.stats.full.saturating_add(1);
            return FnState::Never;
        };
        self.stats.compiled = self.stats.compiled.saturating_add(1);
        // The blob at `offset` is exactly what the validator accepted above,
        // with its one entry at its first byte.
        FnState::Ready {
            compiled,
            entry: Validated::new(offset),
        }
    }

    fn wants(&self, at: &TierFrame<'_>) -> bool {
        match self.mode {
            Mode::Always => true,
            Mode::On => {
                at.entries >= u64::from(crate::tier::DEFAULT_ENTRY_THRESHOLD)
                    || at.back_edges >= u64::from(crate::tier::DEFAULT_BACK_EDGE_THRESHOLD)
            }
        }
    }
}

impl Tier for Jit {
    fn run(&mut self, at: TierFrame<'_>) -> Option<TierRan> {
        let cold = !matches!(
            self.fns.get(&at.code),
            Some(FnState::Ready { .. } | FnState::Never)
        );
        if cold {
            if !self.wants(&at) {
                return None;
            }
            let st = self.compile(&at);
            self.fns.insert(at.code, st);
        }
        let Jit {
            fns,
            region,
            buf,
            ics,
            calls,
            stats,
            ..
        } = self;
        let Some(FnState::Ready { compiled, entry }) = fns.get(&at.code) else {
            return None;
        };
        let p = usize::try_from(at.pc).ok()?;
        if !compiled.worth_entering.get(p).copied().unwrap_or(false) {
            return None;
        }
        let resume = (*compiled.starts.get(p)?)?;
        let fuel = at.back_edge_budget.min(FUEL_PER_ENTRY);
        let size = usize::try_from(
            4u64.checked_add(u64::from(at.function.nparams))?
                .checked_add(u64::from(at.function.nregs))?,
        )
        .ok()?;
        if at.frame.len() < size {
            return None;
        }
        let n = at.function.instrs.len();
        let region = region.as_ref()?;
        // Copy the frame and the function's cache table in.
        buf.clear();
        buf.extend(at.frame.iter().map(|v| v.bits()));
        ics.clear();
        for (shape, slot) in at.ic_entries() {
            ics.extend([u64::from(shape), u64::from(slot)]);
        }
        // The call cache (`front::callspec`, modelling choice 20): the
        // permission, the frame base, an entry per site. Entries are left
        // empty when the frame has no room for a callee's frame.
        calls.clear();
        calls.extend([u64::from(at.may_call), u64::try_from(at.fp).ok()?]);
        let room = at.frame.len().saturating_sub(size)
            >= usize::try_from(fnemit::MAX_FILL).ok()?.checked_add(4)?;
        let mut sites = 0u32;
        for (callee, code, nparams, nregs) in at.call_entries() {
            if room {
                calls.extend([
                    callee,
                    u64::from(code),
                    u64::from(nparams),
                    u64::from(nregs),
                ]);
            } else {
                calls.extend([0, 0, 0, 0]);
            }
            sites = sites.checked_add(1)?;
        }
        if sites != compiled.call_sites {
            return None;
        }
        let mut ctx = Context::new();
        let (table, slots) = at.props;
        // The region table (`front::propspec`, modelling choice 11, and
        // `front::callspec`, 20): the frame and the slots after it, the
        // object table, the slot store, the cache table, the call cache.
        // Five distinct allocations, so the regions are apart.
        let regions = [
            region_of(buf)?,
            region_of(table)?,
            region_of(slots)?,
            region_of(ics)?,
            region_of(calls)?,
        ];
        {
            let w = ctx.words_mut();
            for (k, (base, bytes)) in regions.into_iter().enumerate() {
                *w.get_mut(k.checked_mul(2)?)? = base;
                *w.get_mut(k.checked_mul(2)?.checked_add(1)?)? = bytes;
            }
            for j in 0..fnemit::FN_NLOCALS {
                *w.get_mut(FRAME_WORD.checked_add(j)?)? = 0;
            }
            *w.get_mut(FRAME_WORD.checked_add(fnemit::RESUME_LOCAL)?)? = u64::from(resume);
            *w.get_mut(FRAME_WORD.checked_add(fnemit::FUEL_LOCAL)?)? = fuel;
        }
        stats.entries = stats.entries.saturating_add(1);
        // `buf`, `ics`, `table` and `slots` are not touched by Rust between
        // here and the return of `enter`; the code reaches them only through
        // the region table.
        let exit = clazel_sys::enter(&region.code, *entry, &mut ctx);
        let code = match exit {
            Ok(e) => e.0,
            Err(_) => return fault(fns, stats, at.code),
        };
        let pc = *ctx.words().get(FRAME_WORD.checked_add(fnemit::PC_LOCAL)?)?;
        let left = *ctx
            .words()
            .get(FRAME_WORD.checked_add(fnemit::FUEL_LOCAL)?)?;
        let call = code == u64::from(fnemit::CALL_CODE);
        let known = call || code == u64::from(fnemit::STOP_CODE) || code < 105;
        let pc_ok = usize::try_from(pc).is_ok_and(|q| q <= n);
        let Some(back_edges) = fuel.checked_sub(left) else {
            return fault(fns, stats, at.code);
        };
        if !known || !pc_ok {
            return fault(fns, stats, at.code);
        }
        // A call moved the frame base past the running frame, and only when
        // it was allowed to.
        if call {
            let base = *ctx.words().get(FRAME_WORD)?;
            let want = u64::try_from(size.checked_mul(8)?).ok()?;
            if base != want || !at.may_call {
                return fault(fns, stats, at.code);
            }
        }
        // Copy the frame back: every slot must still be a value.
        let mut vals = Vec::with_capacity(buf.len());
        for &b in buf.iter() {
            match Value::from_bits(b) {
                Some(v) => vals.push(v),
                None => return fault(fns, stats, at.code),
            }
        }
        at.frame.copy_from_slice(&vals);
        let pc = u32::try_from(pc).ok()?;
        stats.ops_run = stats
            .ops_run
            .saturating_add(u64::from(pc.saturating_sub(at.pc)));
        stats.back_edges = stats.back_edges.saturating_add(back_edges);
        if call {
            stats.calls = stats.calls.saturating_add(1);
        }
        Some(TierRan {
            pc,
            back_edges,
            call,
        })
    }
}

/// The base address and the size in bytes of a region of `u64`s.
fn region_of(words: &mut [u64]) -> Option<(u64, u64)> {
    let bytes = u64::try_from(words.len().checked_mul(8)?).ok()?;
    let base = u64::try_from(words.as_mut_ptr().expose_provenance()).ok()?;
    Some((base, bytes))
}

/// A run that left through an unexpected exit: discard it, and never enter
/// the function again.
fn fault(fns: &mut HashMap<u32, FnState>, stats: &mut JitStats, code: u32) -> Option<TierRan> {
    stats.faults = stats.faults.saturating_add(1);
    fns.insert(code, FnState::Never);
    None
}

/// The back end of this machine's instruction set.
#[cfg(target_arch = "x86_64")]
fn translate(body: &crate::cfspec::Node) -> Option<Vec<u8>> {
    crate::cfemit::emit_cf_blob(body, fnemit::FN_NLOCALS, fnemit::STOP_CODE)
}

/// The back end of this machine's instruction set.
#[cfg(target_arch = "aarch64")]
fn translate(body: &crate::cfspec::Node) -> Option<Vec<u8>> {
    let code = u16::try_from(fnemit::STOP_CODE).ok()?;
    crate::a64::cfemit::emit_cf_blob(body, fnemit::FN_NLOCALS, code)
}

/// No back end for this instruction set.
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn translate(_body: &crate::cfspec::Node) -> Option<Vec<u8>> {
    None
}

/// This machine's validator, with the one entry at the blob's start.
#[cfg(target_arch = "x86_64")]
fn validate(blob: &[u8]) -> bool {
    clazel_codecheck::validate::validate(blob, &[0])
}

/// This machine's validator, with the one entry at the blob's start.
#[cfg(target_arch = "aarch64")]
fn validate(blob: &[u8]) -> bool {
    clazel_codecheck::a64::validate::validate(blob, &[0])
}

/// No validator for this instruction set: nothing is accepted.
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn validate(_blob: &[u8]) -> bool {
    false
}

impl Region {
    /// Write `blob` at the next free 16-byte-aligned offset; its offset, or
    /// `None` if it does not fit.
    fn place(&mut self, blob: &[u8]) -> Option<usize> {
        let at = self.next;
        let end = at.checked_add(blob.len())?;
        if end > self.code.len() {
            return None;
        }
        self.write(at, blob).ok()?;
        self.next = end.checked_add(15)? & !15;
        Some(at)
    }

    #[cfg(target_os = "macos")]
    fn write(&mut self, at: usize, blob: &[u8]) -> Result<(), CodeError> {
        self.code.write(at, blob)
    }

    #[cfg(any(target_os = "linux", target_os = "windows"))]
    fn write(&mut self, at: usize, blob: &[u8]) -> Result<(), CodeError> {
        self.writer.write(at, blob)
    }
}

#[cfg(target_os = "macos")]
fn new_region(len: usize) -> Result<Region, CodeError> {
    Ok(Region {
        code: CodeRegion::new(len)?,
        next: CODE_START,
    })
}

#[cfg(any(target_os = "linux", target_os = "windows"))]
fn new_region(len: usize) -> Result<Region, CodeError> {
    let shared = os::SharedCode::create(len)?;
    let writer = shared.map_writable()?;
    let code = shared.map_executable()?;
    Ok(Region {
        code,
        writer,
        _shared: shared,
        next: CODE_START,
    })
}
