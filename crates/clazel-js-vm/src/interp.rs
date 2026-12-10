//! The interpreter loop (phase-7.md item 7.8, first slice).
//!
//! [`Vm`] owns the frame region ([`crate::frame`]), the heap
//! ([`crate::heap`]) and the loaded code. [`Vm::run`] and [`Vm::call`] push a
//! frame and run the loop: it fetches an [`Instr`], runs it, and counts
//! function entries and loop back-edges for jit.md's tiering (J.10); neither
//! count is observable by JS, as `spec::step`'s state shows. Core ops and the
//! fast paths of guarded ops are in [`Vm::step`]; every other case calls a
//! handler of [`crate::handlers`], a plain method over the frame region and
//! the heap, which jit.md's exits will share.
//!
//! # What refines what
//!
//! `spec fn step` is the semantics: for each op, [`Vm::step`] computes
//! `fast_step` when the op is core or its `fast_path` holds, and the handler
//! (uninterpreted there) otherwise. The differential test
//! (`tests/differential.rs`) compares the two for straight-line programs, and
//! it is a test, not a proof: nothing ties this code to the spec.
//!
//! # Differences from the spec's `step`, all listed
//!
//! - **A call passes at most `nparams` arguments to the frame.** The header
//!   keeps the real argument count (`GetArgc`), but an argument past the
//!   parameters has no slot: `spec::pushed_region` copies only `argc <=
//!   nparams`, and the `arguments` object (`CreateUnmappedArguments`) is not
//!   implemented, so nothing can read it yet.
//! - **Constants.** A Number constant is loaded as an int32 when it is an
//!   integer in range other than `-0`, else as a double; the spec leaves the
//!   pool's encoding to the loader (`Code::consts`).
//! - **A step budget.** [`Vm::set_budget`] bounds the back-edges and calls a
//!   run may make, and ends the run as [`Abrupt::Terminated`] when it is
//!   spent: a host's deterministic form of the `Terminator`.
//! - **Limits (phase-7.md 7.19).** The heap's byte limit
//!   ([`Vm::set_heap_limit`]) and the region's slot limit make an op throw a
//!   `RangeError` where the spec has no limit, and so does one native call
//!   more than [`Vm::set_native_depth_limit`] allows. The heap-limit error
//!   comes without a collection first: the VM does not use the collector of
//!   item 7.6 yet.
//! - **No inline-cache entries for globals or prototype hits**, only own data
//!   properties of non-dictionary shapes, as `spec::IcEntry` models.
//!
//! # Unwinding
//!
//! A throw looks in the current function's exception table at the `pc` of
//! the op that threw; if no entry covers it, the frame is popped through its
//! return address and the search continues at the caller's call op, until a
//! frame whose return address is [`crate::frame::RET_NONE`] (the entry of
//! [`Vm::call`]) is left, which makes the throw the result of that call.

use crate::bytecode::{Const, Flavor, FunctionCode, FunctionKind, Instr, Program, check_program};
use crate::frame::{
    FrameError, HDR_ARGC, HDR_CALLEE, HDR_RET, KIND_CONSTRUCT, KIND_PLAIN, RET_NONE, Region, Ret,
    enc_argc, frame_size, pack_ret, unpack_ret,
};
use crate::heap::{Heap, HeapError, ObjKind};
use crate::numeric::{self, Num, num};
use clazel_js_heap::shape::Attrs;
use clazel_js_heap::string::{JsString, Key};
use clazel_js_heap::symbol::SymbolId;
use clazel_js_heap::symbol::contract::WELL_KNOWN;
use clazel_js_heap::value::Value;
use std::any::Any;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// The shared termination flag (phase-7.md, "Limits and stopping"). A host
/// sets it from another thread; the loop reads it at every back-edge and call
/// and ends the run with [`Abrupt::Terminated`], which JS cannot catch. The
/// embedding API (`clazel-js`, an open pull request) will wrap this.
#[derive(Clone, Debug, Default)]
pub struct Terminator(Arc<AtomicBool>);

impl Terminator {
    /// A flag that is clear.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Asks the engine to stop.
    pub fn terminate(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    /// Clears the flag.
    pub fn reset(&self) {
        self.0.store(false, Ordering::Relaxed);
    }

    /// Whether the flag is set.
    #[must_use]
    pub fn is_set(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }
}

/// How a run ended other than by returning a value.
#[derive(Clone, Debug, PartialEq)]
pub enum Abrupt {
    /// A JS exception: the thrown value. Catchable by JS.
    Throw(Value),
    /// A construct this slice does not implement, named. Not catchable.
    NotYet(String),
    /// The [`Terminator`] was set, or the step budget ran out. Not catchable.
    Terminated,
    /// The heap's arena is full or a string is too long. Not catchable.
    OutOfMemory,
    /// An invariant of the VM does not hold (an unchecked program, a stale
    /// reference). Unreachable by construction; reported, not a panic.
    Internal(&'static str),
}

impl From<FrameError> for Abrupt {
    fn from(_: FrameError) -> Self {
        Abrupt::Internal("frame index out of the region")
    }
}

impl From<HeapError> for Abrupt {
    fn from(e: HeapError) -> Self {
        match e {
            HeapError::Corrupt => Abrupt::Internal("heap invariant"),
            _ => Abrupt::OutOfMemory,
        }
    }
}

/// A native function: `this`, the arguments, the result. While it runs,
/// [`Vm::active_function`] is its own function object and [`Vm::new_target`]
/// is `undefined` for a call and the constructor for a `new`.
pub type NativeFn = fn(&mut Vm, Value, &[Value]) -> Result<Value, Abrupt>;

/// Makes the `[[Get]]` and `[[Set]]` of a lazy accessor pair from the
/// embedder's number for it (`Vm::set_lazy_accessor_maker`).
pub type LazyAccessorMaker = fn(&mut Vm, u32) -> Result<(Value, Value), Abrupt>;

/// The objects a realm's built-ins share (§6.1.7.4† "Well-Known Intrinsic
/// Objects"). [`Vm::new`] makes the first two; `clazel-js-builtins` installs
/// the others with [`Vm::set_intrinsic`]. The VM reads them where the
/// standard names an intrinsic: the prototype of a thrown error, of a
/// wrapper object, of a primitive's property lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intrinsic {
    /// `%Object.prototype%`.
    ObjectPrototype,
    /// `%Function.prototype%`.
    FunctionPrototype,
    /// `%Error.prototype%`.
    ErrorPrototype,
    /// `%TypeError.prototype%`.
    TypeErrorPrototype,
    /// `%RangeError.prototype%`.
    RangeErrorPrototype,
    /// `%SyntaxError.prototype%`.
    SyntaxErrorPrototype,
    /// `%ReferenceError.prototype%`.
    ReferenceErrorPrototype,
    /// `%Boolean.prototype%`.
    BooleanPrototype,
    /// `%Number.prototype%`.
    NumberPrototype,
    /// `%String.prototype%`.
    StringPrototype,
    /// `%Array.prototype%`.
    ArrayPrototype,
    /// `%Array%`.
    ArrayConstructor,
    /// `%Symbol.prototype%`.
    SymbolPrototype,
    /// `%Iterator.prototype%` (§27.1.2†).
    IteratorPrototype,
    /// `%ArrayIteratorPrototype%` (§23.1.5.2†).
    ArrayIteratorPrototype,
    /// `%StringIteratorPrototype%` (§22.1.5.1†).
    StringIteratorPrototype,
    /// Not an intrinsic of the standard: the GlobalSymbolRegistry List
    /// (§20.4.2.2.1†) of `Symbol.for`, kept as an object without a
    /// prototype that no script can reach (its keys are the registered
    /// strings, its values the Symbols).
    SymbolRegistry,
    /// `%Promise.prototype%` (§27.2.5†).
    PromisePrototype,
    /// `%Promise%` (§27.2.3†).
    PromiseConstructor,
    /// The built-in function of PromiseReactionJob (§27.2.2.1†): the callee
    /// of the job HostEnqueuePromiseJob queues for a reaction.
    PromiseReactionJob,
    /// The built-in function of PromiseResolveThenableJob (§27.2.2.2†).
    PromiseResolveThenableJob,
    /// `%RegExp.prototype%` (§22.2.6†).
    RegExpPrototype,
    /// `%RegExp%` (§22.2.4†): the constructor a regular expression literal
    /// runs (`NewRegExp`, RegExpCreate §22.2.3.1†).
    RegExpConstructor,
    /// `%RegExpStringIteratorPrototype%` (§22.2.9.1†).
    RegExpStringIteratorPrototype,
    /// `%AggregateError.prototype%` (§20.5.7†).
    AggregateErrorPrototype,
    /// `%Map.prototype%` (§24.1.3†).
    MapPrototype,
    /// `%MapIteratorPrototype%` (§24.1.5.2†).
    MapIteratorPrototype,
    /// `%Set.prototype%` (§24.2.4†).
    SetPrototype,
    /// `%SetIteratorPrototype%` (§24.2.6.2†).
    SetIteratorPrototype,
    /// `%WeakMap.prototype%` (§24.3.3†).
    WeakMapPrototype,
    /// `%WeakSet.prototype%` (§24.4.3†).
    WeakSetPrototype,
    /// `%GeneratorFunction.prototype%` (§27.3.3†): the [[Prototype]] of
    /// generator functions.
    GeneratorFunctionPrototype,
    /// `%GeneratorPrototype%`, `%GeneratorFunction.prototype.prototype%`
    /// (§27.5.1†): the prototype of a generator object whose function's
    /// `prototype` is not an Object.
    GeneratorPrototype,
    /// `%AsyncFunction.prototype%` (§27.7.3†).
    AsyncFunctionPrototype,
    /// `%AsyncGeneratorFunction.prototype%` (§27.4.3†).
    AsyncGeneratorFunctionPrototype,
    /// `%AsyncGeneratorPrototype%` (§27.6.1†).
    AsyncGeneratorPrototype,
    /// `%AsyncFromSyncIteratorPrototype%` (§27.1.6.2†).
    AsyncFromSyncIteratorPrototype,
    /// `%Date.prototype%` (§21.4.4†).
    DatePrototype,
    /// `%eval%` (§19.2.1): the function a direct eval compares the callee
    /// with (CallExpression evaluation §13.3.6.1 step 6.b).
    Eval,
}

/// The most natives that may run one inside another, until
/// [`Vm::set_native_depth_limit`] says otherwise (and one more nested run of
/// the interpreter loop, see [`Vm::execute`]).
///
/// Both live on the host stack. Measured on aarch64 macOS (2026-11), one
/// level of JS calling a native that calls JS back (`forEach`, `map`,
/// `call`) takes about 40 KB of it in an unoptimised build and about 1.5 KB
/// in an optimised one. 32 levels is about 1.3 MB unoptimised, which a
/// 2 MiB thread (Rust's default, and what tests run on) holds with room for
/// its caller. An embedder on a larger stack may raise it.
pub const DEFAULT_NATIVE_DEPTH: u32 = 32;

/// The deepest nesting the VM's own recursive algorithms (`JSON.parse`,
/// `JSON.stringify`) take, until [`Vm::set_nesting_depth_limit`] says
/// otherwise: `clazel-json`'s own bound, so the default changes nothing.
pub const DEFAULT_NESTING_DEPTH: u32 = 512;

/// The RegExp backtrack stack's size in entries, until
/// [`Vm::set_regexp_backtrack_limit`] says otherwise (`clazel-js-regexp`'s own
/// default).
pub const DEFAULT_REGEXP_BACKTRACK: u64 = 1 << 20;

/// How many [`Intrinsic`]s there are.
const INTRINSICS: usize = 39;

/// What a built-in asks the embedder about the world ([`Vm::world`]): the two
/// host-defined answers `Date` needs, which `clazel-js` forwards to its
/// `Host` (`now_ms` and `local_tza`). The built-ins never read the clock or
/// the time zone themselves.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum World {
    /// The current time in milliseconds since the Unix epoch.
    NowMs,
    /// ECMA-262's `LocalTZA ( t, isUTC )` (§21.4.1.26†): the local time zone's
    /// offset from UTC in milliseconds at `time_ms`, which is a UTC time if
    /// `is_utc` and a local time otherwise.
    LocalTza {
        /// The time to convert.
        time_ms: f64,
        /// Whether `time_ms` is a UTC time.
        is_utc: bool,
    },
}

/// The embedder's answer to a [`World`] question, installed with
/// [`Vm::set_world_hook`].
pub type WorldHook = fn(&mut Vm, World) -> f64;

/// The hint of ToPrimitive (§7.1.1†).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hint {
    /// `default`.
    Default,
    /// `number`.
    Number,
    /// `string`.
    String,
}

/// The state of a bound function exotic object (§10.4.1†):
/// `[[BoundTargetFunction]]`, `[[BoundThis]]`, `[[BoundArguments]]`.
#[derive(Clone, Debug)]
pub(crate) struct BoundFn {
    pub(crate) target: Value,
    pub(crate) this: Value,
    pub(crate) args: Vec<Value>,
}

/// A constant of a loaded function.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ConstVal {
    /// A value of the pool.
    Value(Value),
    /// A declaration record or other table the handler reads from the code.
    Record,
    /// A constant this slice cannot load.
    Unsupported(&'static str),
}

/// An inline-cache entry (`spec::IcEntry`): shape id 0 never hits.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct IcEntry {
    pub(crate) shape: u32,
    pub(crate) slot: u32,
}

/// A call site's cache entry, which a [`Tier`] reads (`clazel-jit`'s
/// `front::callspec`, modelling choice 20): the callee the site last called,
/// when it was a closure the fast call takes ([`Vm::fast_callable`]), and
/// that closure's code, parameter count and register count. `callee` 0:
/// empty.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CallEntry {
    pub(crate) callee: u64,
    pub(crate) code: u32,
    pub(crate) nparams: u32,
    pub(crate) nregs: u32,
}

/// Why the `Call` ops the interpreter ran while a [`Tier`] was installed
/// would, or would not, be taken by compiled code: one count per reason,
/// the first that applies (see [`Vm::call_census`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallCensus {
    /// The callee is not a closure (a native, a bound function, a proxy, or
    /// not callable).
    pub not_closure: u64,
    /// A class constructor, generator or async function.
    pub kind: u64,
    /// A sloppy-mode function that reads `this` (`GetThis`), which the call
    /// must coerce.
    pub sloppy_this: u64,
    /// The function makes an `arguments` object or a rest array.
    pub arguments: u64,
    /// More arguments than parameters.
    pub extra_args: u64,
    /// Parameters and registers together more than [`TIER_CALL_SLOTS`].
    pub too_many_slots: u64,
    /// Of `too_many_slots`, those with at most 64.
    pub slots_to_64: u64,
    /// None of the above: compiled code would make this call.
    pub fast: u64,
    /// Of `fast`, sloppy-mode functions (that do not read `this`).
    pub fast_sloppy: u64,
    /// Of `fast`, calls whose site's cache entry already named the callee:
    /// a compiled caller would have made them itself.
    pub fast_cached: u64,
}

/// The most parameter and register slots of a callee that compiled code
/// fills when it makes a call (`clazel-jit`'s `callspec::max_fill`).
pub const TIER_CALL_SLOTS: u32 = 16;

/// The most slots after the running frame that [`TierFrame::frame`] holds,
/// where a [`Tier`] may write the frame of a call it makes (fewer at the end
/// of the region).
pub const TIER_CALL_ROOM: usize = 20;

/// A function, loaded into a VM.
#[derive(Debug)]
pub(crate) struct LoadedFn {
    pub(crate) code: FunctionCode,
    pub(crate) consts: Vec<ConstVal>,
    pub(crate) keys: Vec<Option<Key>>,
    /// The index in the VM's table of the first function of this function's
    /// program: `NewClosure::func` and the declarations are relative to it.
    pub(crate) base: u32,
    pub(crate) ics: Vec<IcEntry>,
    /// The call cache, one entry per `Call` op in order.
    pub(crate) calls: Vec<CallEntry>,
    /// For each op, its call site if it is a `Call`.
    pub(crate) call_site: Vec<Option<u32>>,
    pub(crate) entries: u64,
    pub(crate) back_edges: u64,
    pub(crate) name_value: Option<Value>,
    /// Whether the function reads the arguments past its parameters
    /// (`arguments` or a rest parameter): a call then keeps its argument list
    /// for the op that makes the object (`crate::host`, "Arguments").
    pub(crate) needs_args: bool,
    /// Whether the function reads its `this` (`GetThis`): when it does not,
    /// the `this` a call binds is never read (only `GetThis` reads a plain
    /// frame's header slot), so a call need not coerce it.
    pub(crate) reads_this: bool,
}

/// A script loaded into a VM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Script {
    /// The index of the script's own function in the VM's code table.
    pub main: u32,
}

/// How an exception's unwinding ended (see `Vm::unwind`).
enum Unwound {
    /// A handler caught it, or a suspendable frame settled its object with it
    /// and returned to its caller.
    Caught,
    /// It left the entry frame.
    Escaped,
    /// A suspendable entry frame settled its object with it and returned.
    Done(Value),
}

/// What the loop does after an op.
pub(crate) enum Flow {
    Continue,
    Done(Value),
}

/// The prototypes and strings the VM makes at the start.
#[derive(Debug)]
pub(crate) struct Atoms {
    pub(crate) object_proto: Value,
    pub(crate) function_proto: Value,
    pub(crate) undefined: Value,
    pub(crate) object: Value,
    pub(crate) boolean: Value,
    pub(crate) number: Value,
    pub(crate) string: Value,
    pub(crate) function: Value,
    pub(crate) symbol: Value,
    pub(crate) k_length: Key,
    pub(crate) k_name: Key,
    pub(crate) k_message: Key,
    pub(crate) k_prototype: Key,
    pub(crate) k_constructor: Key,
    pub(crate) k_next: Key,
    pub(crate) k_done: Key,
    pub(crate) k_value: Key,
    pub(crate) k_return: Key,
}

/// Limits of a [`Vm`].
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The frame region's slot limit: the depth of JS calls.
    pub region_slots: usize,
    /// The arena's cell limit.
    pub heap_cells: usize,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            region_slots: 1 << 18,
            heap_cells: 1 << 24,
        }
    }
}

/// A compiled tier for the interpreter loop (jit.md items J.10 and J.11): the
/// JIT, which `clazel-jit` implements and the embedder installs with
/// [`Vm::set_tier`]. The VM does not depend on it.
///
/// Before each op of the running frame the loop calls [`Tier::run`] with the
/// function, the `pc` and the frame's slots (phase-7.md, "Shapes fixed here
/// for the JIT": the interpreter and the JIT read and write the same slots).
/// The tier may run compiled code for that function from `pc`. That code
/// reads and writes the frame, reads the function's inline-cache entries and
/// the heap's object table ([`TierFrame::props`]), and writes property slots
/// there, and it stops at the first op it does not complete itself (an exit
/// to the op's handler). The tier returns the `pc` of that op, and the
/// interpreter runs it as it would have anyway. So a tier may do only what
/// the ops it ran would have done to the frame and to the objects' property
/// values (a `SetProp` whose inline cache hits), and nothing to the rest of
/// the machine; it returns `None` when it ran nothing.
///
/// The one exception is a `Loop` back-edge, which also counts toward the
/// function's tiering counter and spends the step budget ([`Vm::set_budget`]).
/// The tier may take at most [`TierFrame::back_edge_budget`] of them (none
/// when the [`Terminator`] is set), and reports how many it took
/// ([`TierRan::back_edges`]); the loop charges them as its own `Loop` would
/// have. A back-edge the tier does not take, it stops at, and the
/// interpreter's `Loop` checks the flag and the budget there.
///
/// The tier may also make a call ([`TierRan::call`]): at a `Call` op whose
/// callee is the one its site's cache entry names
/// ([`TierFrame::call_entries`], filled only for closures the fast call
/// takes), it writes the callee's frame into the slots after the running
/// frame ([`TierFrame::frame`]) as the interpreter's `Call` would push it,
/// and stops at the `Call`. The loop then makes that frame the running one,
/// charges the call to the step budget and the callee's entry counter, and
/// goes on at the callee's first op. It does so only when it has checked
/// the callee again and the [`Terminator`] and the budget allow the call;
/// otherwise it runs the `Call` itself, which overwrites those slots. A
/// tier may call only when [`TierFrame::may_call`] says so.
pub trait Tier: Send + std::fmt::Debug {
    /// Run compiled code for `at`'s function from `at.pc`, if there is any;
    /// where the interpreter goes on from, or `None` if nothing ran.
    fn run(&mut self, at: TierFrame<'_>) -> Option<TierRan>;
}

/// What a [`Tier`] ran.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TierRan {
    /// The op the interpreter runs next.
    pub pc: u32,
    /// The `Loop` back-edges the compiled code took, at most
    /// [`TierFrame::back_edge_budget`].
    pub back_edges: u64,
    /// The code stopped at a `Call` op after writing the callee's frame
    /// after the running one (see [`Tier`]).
    pub call: bool,
}

/// What [`Tier::run`] is handed: the running function and its frame.
pub struct TierFrame<'a> {
    /// The function's index in the VM's code table (stable while the VM lives).
    pub code: u32,
    /// The op the interpreter would run next.
    pub pc: u32,
    /// How many times the function was entered.
    pub entries: u64,
    /// How many loop back-edges it took.
    pub back_edges: u64,
    /// How many `Loop` back-edges the tier may take before it must leave the
    /// next one to the interpreter: `0` when the [`Terminator`] is set, else
    /// the step budget ([`Vm::set_budget`]).
    pub back_edge_budget: u64,
    /// The function's bytecode.
    pub function: &'a FunctionCode,
    consts: &'a [ConstVal],
    /// The running frame's base slot in the region.
    pub fp: usize,
    /// The slots from the frame base: the frame (the header, the arguments
    /// and the registers, `frame_size` of the function), then up to
    /// [`TIER_CALL_ROOM`] slots after it, where a call's frame goes.
    pub frame: &'a mut [Value],
    /// Whether the tier may make a call: the [`Terminator`] is clear and
    /// the step budget allows a call after [`TierFrame::back_edge_budget`]
    /// back-edges, which is then one less than the interpreter's budget.
    pub may_call: bool,
    ics: &'a [IcEntry],
    calls: &'a [CallEntry],
    /// The heap's object table and slot store (`Heap::prop_regions`), which
    /// compiled `GetProp` and `SetProp` read, and whose slot values a
    /// `SetProp` writes as the interpreter's cache hit would.
    pub props: (&'a mut [u64], &'a mut [u64]),
}

impl TierFrame<'_> {
    /// The function's inline-cache entries, `(shape, slot)` for each site in
    /// order (shape 0: empty).
    pub fn ic_entries(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.ics.iter().map(|e| (e.shape, e.slot))
    }

    /// The function's call-cache entries, `(callee, code, nparams, nregs)`
    /// for each call site in order (callee 0: empty). A filled entry names a
    /// closure the fast call takes: no `this` coercion, no `arguments`
    /// object, not a class constructor, generator or async function.
    pub fn call_entries(&self) -> impl Iterator<Item = (u64, u32, u32, u32)> + '_ {
        self.calls
            .iter()
            .map(|e| (e.callee, e.code, e.nparams, e.nregs))
    }

    /// The value `LoadConst` of constant `k` stores, or `None` if that
    /// constant is not one the op loads (a record, or not supported).
    #[must_use]
    pub fn konst(&self, k: u32) -> Option<Value> {
        match self.consts.get(usize::try_from(k).ok()?)? {
            ConstVal::Value(v) => Some(*v),
            _ => None,
        }
    }
}

impl std::fmt::Debug for TierFrame<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TierFrame")
            .field("code", &self.code)
            .field("pc", &self.pc)
            .finish_non_exhaustive()
    }
}

/// The virtual machine: region, heap, code, and the running frame.
#[derive(Debug)]
pub struct Vm {
    pub(crate) heap: Heap,
    pub(crate) region: Region,
    pub(crate) codes: Vec<LoadedFn>,
    pub(crate) fp: usize,
    pub(crate) pc: usize,
    pub(crate) cur: usize,
    /// The first slot after the running frame.
    pub(crate) top: usize,
    pub(crate) exception: Value,
    pub(crate) global: Value,
    /// The global declarative record: name, value (the hole until
    /// initialized), and whether it is a constant.
    pub(crate) global_lex: HashMap<Key, (Value, bool)>,
    /// The `VarNames` of the global environment record.
    pub(crate) var_names: HashSet<Key>,
    /// The native functions, and whether each has `[[Construct]]`.
    pub(crate) natives: Vec<(NativeFn, bool)>,
    pub(crate) bound: Vec<BoundFn>,
    /// The Symbol values, by id: the cell of each (the well-known symbols
    /// are ids 0 to 12).
    pub(crate) symbols: Vec<Value>,
    pub(crate) intrinsics: [Value; INTRINSICS],
    pub(crate) new_target: Value,
    pub(crate) active: Value,
    /// How many natives are running, one inside another (each re-enters the
    /// interpreter or another native on the host stack).
    pub(crate) native_depth: u32,
    /// How many runs of the interpreter loop are on the host stack (see
    /// [`Vm::execute`]).
    pub(crate) reentry_depth: u32,
    pub(crate) terminator: Terminator,
    pub(crate) budget: u64,
    /// The limits of phase-7.md 7.19 that the VM checks itself (see the
    /// setters).
    pub(crate) native_limit: u32,
    pub(crate) nesting_limit: u32,
    pub(crate) regexp_backtrack_limit: u64,
    pub(crate) atoms: Atoms,
    /// The embedder's state (`clazel-js`'s runtime), see [`Vm::set_embedder`].
    pub(crate) embedder: Option<Box<dyn Any + Send>>,
    /// Makes the functions of a lazy accessor pair, see
    /// [`Vm::set_lazy_accessor_maker`].
    pub(crate) lazy_accessor_maker: Option<LazyAccessorMaker>,
    /// The embedder's answers about the clock and the time zone, see
    /// [`Vm::set_world_hook`].
    pub(crate) world_hook: Option<WorldHook>,
    /// Host objects, the slots of native functions and the job queue
    /// ([`crate::host`]).
    pub(crate) host: crate::host::HostState,
    /// The compiled tier, if the embedder installed one ([`Vm::set_tier`]).
    pub(crate) tier: Option<Box<dyn Tier>>,
    /// See [`Vm::call_census`].
    pub(crate) call_census: CallCensus,
}

impl Vm {
    /// A VM with an empty global object.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`] if `config.heap_cells` is too small for the
    /// VM's own first cells.
    pub fn new(config: Config) -> Result<Self, Abrupt> {
        let mut heap = Heap::new(config.heap_cells);
        let object_proto = heap.new_object(Value::NULL, ObjKind::Plain)?;
        let function_proto = heap.new_object(object_proto, ObjKind::Plain)?;
        let global = heap.new_object(object_proto, ObjKind::Plain)?;
        let atoms = Atoms {
            object_proto,
            function_proto,
            undefined: heap.new_str("undefined")?,
            object: heap.new_str("object")?,
            boolean: heap.new_str("boolean")?,
            number: heap.new_str("number")?,
            string: heap.new_str("string")?,
            function: heap.new_str("function")?,
            symbol: heap.new_str("symbol")?,
            k_length: heap.intern_str("length")?,
            k_name: heap.intern_str("name")?,
            k_message: heap.intern_str("message")?,
            k_prototype: heap.intern_str("prototype")?,
            k_constructor: heap.intern_str("constructor")?,
            k_next: heap.intern_str("next")?,
            k_done: heap.intern_str("done")?,
            k_value: heap.intern_str("value")?,
            k_return: heap.intern_str("return")?,
        };
        // The well-known symbols (§6.1.5.1†, Table 1), ids 0 to 12 as
        // `clazel-js-heap`'s symbol contract numbers them (Y1); each
        // `[[Description]]` is "Symbol." and the name.
        let mut symbols = Vec::with_capacity(WELL_KNOWN.len());
        for (id, name) in (0u32..).zip(WELL_KNOWN) {
            let description = heap.new_str(&format!("Symbol.{name}"))?;
            symbols.push(heap.alloc(crate::heap::Cell::Symbol(crate::heap::Sym {
                id: SymbolId(id),
                description,
            }))?);
        }
        // §19.1 Value Properties of the Global Object: `undefined`, `NaN` and
        // `Infinity` are not writable, enumerable or configurable.
        for (name, v) in [
            ("undefined", Value::UNDEFINED),
            ("NaN", Value::double(f64::NAN)),
            ("Infinity", Value::double(f64::INFINITY)),
        ] {
            let k = heap.intern_str(name)?;
            heap.define(global, k, v, Attrs(0))?;
        }
        Ok(Self {
            heap,
            region: Region::new(config.region_slots),
            codes: Vec::new(),
            fp: 0,
            pc: 0,
            cur: 0,
            top: 0,
            exception: Value::UNDEFINED,
            global,
            global_lex: HashMap::new(),
            var_names: HashSet::new(),
            natives: Vec::new(),
            bound: Vec::new(),
            symbols,
            intrinsics: std::array::from_fn(|i| {
                if i == Intrinsic::ObjectPrototype as usize {
                    object_proto
                } else if i == Intrinsic::FunctionPrototype as usize {
                    function_proto
                } else {
                    Value::UNDEFINED
                }
            }),
            new_target: Value::UNDEFINED,
            active: Value::UNDEFINED,
            native_depth: 0,
            reentry_depth: 0,
            terminator: Terminator::new(),
            budget: u64::MAX,
            native_limit: DEFAULT_NATIVE_DEPTH,
            nesting_limit: DEFAULT_NESTING_DEPTH,
            regexp_backtrack_limit: DEFAULT_REGEXP_BACKTRACK,
            atoms,
            embedder: None,
            lazy_accessor_maker: None,
            world_hook: None,
            host: crate::host::HostState::default(),
            tier: None,
            call_census: CallCensus::default(),
        })
    }

    /// The termination flag of this VM; setting it from another thread ends
    /// the run at its next back-edge or call.
    #[must_use]
    pub fn terminator(&self) -> Terminator {
        self.terminator.clone()
    }

    /// Stores the embedder's own state in the VM, replacing what was there.
    ///
    /// A [`NativeFn`] is a plain function pointer that gets only `&mut Vm`, so
    /// an embedder whose natives are closures (`clazel-js`) keeps the table of
    /// closures here and finds it again from inside the native. The VM never
    /// looks at it. Dropping the VM drops it.
    pub fn set_embedder<T: Any + Send>(&mut self, data: T) {
        self.embedder = Some(Box::new(data));
    }

    /// Installs a compiled tier (jit.md J.10): from now on the loop offers it
    /// every op boundary of the running frame (see [`Tier`]). `None` removes
    /// it, which is the JIT-off mode.
    pub fn set_tier(&mut self, tier: Option<Box<dyn Tier>>) {
        self.tier = tier;
    }

    /// Why the `Call` ops run in the interpreter while a tier was installed
    /// were or were not ones compiled code makes itself.
    #[must_use]
    pub fn call_census(&self) -> CallCensus {
        self.call_census
    }

    /// Installs the embedder's answers to [`World`] questions (the clock and
    /// the time zone, for `Date`).
    pub fn set_world_hook(&mut self, hook: WorldHook) {
        self.world_hook = Some(hook);
    }

    /// Asks the embedder about the world. A VM without a hook has no clock
    /// and no time zone: the time is `0` (the epoch) and the offset is `0`
    /// (UTC), so `Date` still works and is deterministic.
    pub fn world(&mut self, question: World) -> f64 {
        match self.world_hook {
            Some(hook) => hook(self, question),
            None => 0.0,
        }
    }

    /// The embedder's state, if it is a `T`.
    #[must_use]
    pub fn embedder<T: Any>(&self) -> Option<&T> {
        self.embedder.as_deref().and_then(|e| e.downcast_ref::<T>())
    }

    /// The embedder's state, mutably, if it is a `T`.
    pub fn embedder_mut<T: Any>(&mut self) -> Option<&mut T> {
        self.embedder
            .as_deref_mut()
            .and_then(|e| e.downcast_mut::<T>())
    }

    /// Bounds the back-edges and calls the VM may still make; when spent, a
    /// run ends as [`Abrupt::Terminated`].
    pub fn set_budget(&mut self, steps: u64) {
        self.budget = steps;
    }

    // -----------------------------------------------------------------
    // Limits (phase-7.md 7.19). Each is the embedder's; the defaults are
    // the constants above.
    // -----------------------------------------------------------------

    /// Sets the heap's byte limit ([`crate::heap::Heap`]'s byte count). An
    /// allocation past it is a `RangeError`, made from a small reserve past
    /// the limit (see [`Vm::execute`]); bytes already counted stay counted.
    pub fn set_heap_limit(&mut self, bytes: u64) {
        self.heap.set_byte_limit(bytes);
    }

    /// Sets how many natives may run one inside another; one more is a
    /// `RangeError`. The host stack must hold that many re-entries of the
    /// interpreter: see [`DEFAULT_NATIVE_DEPTH`].
    pub fn set_native_depth_limit(&mut self, depth: u32) {
        self.native_limit = depth;
    }

    /// The nesting limit of the VM's recursive built-ins.
    #[must_use]
    pub fn nesting_depth_limit(&self) -> u32 {
        self.nesting_limit
    }

    /// Sets the nesting limit of the VM's recursive built-ins (`JSON.parse`,
    /// `JSON.stringify`); each also has a fixed bound of its own, and the
    /// smaller applies.
    pub fn set_nesting_depth_limit(&mut self, depth: u32) {
        self.nesting_limit = depth;
    }

    /// The RegExp backtrack stack's size in entries, for the RegExp
    /// built-ins.
    #[must_use]
    pub fn regexp_backtrack_limit(&self) -> u64 {
        self.regexp_backtrack_limit
    }

    /// Sets the RegExp backtrack stack's size in entries.
    pub fn set_regexp_backtrack_limit(&mut self, entries: u64) {
        self.regexp_backtrack_limit = entries;
    }

    /// The termination check for a native in a long loop of its own (one
    /// that calls no function, so the interpreter's checks at calls and
    /// back-edges do not see it).
    ///
    /// # Errors
    /// [`Abrupt::Terminated`] once the [`Terminator`] is set.
    pub fn check_terminated(&self) -> Result<(), Abrupt> {
        if self.terminator.is_set() {
            return Err(Abrupt::Terminated);
        }
        Ok(())
    }

    /// The `RangeError` that reports the heap limit, made from the reserve
    /// past it; [`Abrupt::OutOfMemory`] when even the reserve is spent.
    ///
    /// phase-7.md 7.19 asks for a full collection before the error. The VM
    /// does not use the collector of item 7.6 yet, so there is nothing to
    /// collect: the error comes at once.
    pub(crate) fn heap_limit_error(&mut self) -> Abrupt {
        let was = self.heap.set_reserve_open(true);
        let e = self.range_error("Out of memory: the heap limit was reached");
        self.heap.set_reserve_open(was);
        match e {
            Abrupt::Throw(v) => Abrupt::Throw(v),
            _ => Abrupt::OutOfMemory,
        }
    }

    /// `r`, with [`Abrupt::OutOfMemory`] turned into the `RangeError` that
    /// reports the heap limit ([`Vm::heap_limit_error`]).
    pub(crate) fn report_heap_limit<T>(&mut self, r: Result<T, Abrupt>) -> Result<T, Abrupt> {
        match r {
            Err(Abrupt::OutOfMemory) => Err(self.heap_limit_error()),
            other => other,
        }
    }

    /// The global object.
    #[must_use]
    pub fn global(&self) -> Value {
        self.global
    }

    /// The heap, for reading results.
    #[must_use]
    pub fn heap(&self) -> &Heap {
        &self.heap
    }

    /// A slot of the frame region, as the JIT reads it (`spec::State::region`).
    #[must_use]
    pub fn region_slot(&self, i: usize) -> Option<Value> {
        self.region.get(i).ok()
    }

    /// How many times function `code` was entered (jit.md J.10's counter).
    #[must_use]
    pub fn entries(&self, code: u32) -> Option<u64> {
        let i = usize::try_from(code).ok()?;
        self.codes.get(i).map(|f| f.entries)
    }

    /// How many back-edges function `code` took.
    #[must_use]
    pub fn back_edges(&self, code: u32) -> Option<u64> {
        let i = usize::try_from(code).ok()?;
        self.codes.get(i).map(|f| f.back_edges)
    }

    // -----------------------------------------------------------------
    // Loading
    // -----------------------------------------------------------------

    /// Loads a compiled script: checks it ([`check_program`]) and its
    /// constant pools become heap values.
    ///
    /// # Errors
    /// [`Abrupt::Internal`] if the program is ill-formed,
    /// [`Abrupt::OutOfMemory`] if the heap is full.
    pub fn load(&mut self, program: &Program) -> Result<Script, Abrupt> {
        check_program(program).map_err(Abrupt::Internal)?;
        let base = u32::try_from(self.codes.len()).map_err(|_| Abrupt::OutOfMemory)?;
        let main = base.checked_add(program.main).ok_or(Abrupt::OutOfMemory)?;
        for f in &program.functions {
            let loaded = self.load_function(f, base)?;
            self.codes.push(loaded);
        }
        Ok(Script { main })
    }

    fn load_function(&mut self, f: &FunctionCode, base: u32) -> Result<LoadedFn, Abrupt> {
        let mut consts = Vec::with_capacity(f.consts.len());
        let mut keys = Vec::with_capacity(f.consts.len());
        for c in &f.consts {
            let (cv, key) = match c {
                Const::Number(bits) => (
                    ConstVal::Value(number_constant(f64::from_bits(*bits))),
                    None,
                ),
                Const::String(units) => {
                    let s = JsString::from_units(units).map_err(|_| Abrupt::OutOfMemory)?;
                    let key = self.heap.intern(&s)?;
                    (ConstVal::Value(self.heap.new_string(s)?), Some(key))
                }
                Const::BigInt(_) => (ConstVal::Unsupported("BigInt literals"), None),
                Const::GlobalDeclarations(_)
                | Const::RegExp(_)
                | Const::Template(_)
                | Const::ArgumentsMap(_)
                | Const::EvalScope(_) => (ConstVal::Record, None),
            };
            consts.push(cv);
            keys.push(key);
        }
        let nics = usize::try_from(f.nics).map_err(|_| Abrupt::OutOfMemory)?;
        let mut nsites: u32 = 0;
        let mut call_site = Vec::with_capacity(f.instrs.len());
        for i in &f.instrs {
            if matches!(i, Instr::Call { .. }) {
                call_site.push(Some(nsites));
                nsites = nsites.checked_add(1).ok_or(Abrupt::OutOfMemory)?;
            } else {
                call_site.push(None);
            }
        }
        let nsites = usize::try_from(nsites).map_err(|_| Abrupt::OutOfMemory)?;
        Ok(LoadedFn {
            code: f.clone(),
            consts,
            keys,
            base,
            ics: vec![IcEntry::default(); nics],
            calls: vec![CallEntry::default(); nsites],
            call_site,
            entries: 0,
            back_edges: 0,
            name_value: None,
            reads_this: f.instrs.iter().any(|i| matches!(i, Instr::GetThis { .. })),
            needs_args: f.instrs.iter().any(|i| {
                matches!(
                    i,
                    Instr::CreateUnmappedArguments { .. }
                        | Instr::CreateMappedArguments { .. }
                        | Instr::CreateRestArray { .. }
                )
            }),
        })
    }

    /// Runs a loaded script with `this` the global object, and returns the
    /// value its function returns.
    ///
    /// # Errors
    /// The [`Abrupt`] the run ended with.
    pub fn run(&mut self, script: &Script) -> Result<Value, Abrupt> {
        let global = self.global;
        let main = usize::try_from(script.main).map_err(|_| Abrupt::Internal("script index"))?;
        let f = self.new_closure(main, Value::UNDEFINED)?;
        self.call(f, global, &[])
    }

    // -----------------------------------------------------------------
    // Calls and frames
    // -----------------------------------------------------------------

    /// Calls a function value: a native runs at once; a closure gets a frame
    /// on top of the running one and the loop runs until it returns. Natives
    /// call back into JS through this.
    ///
    /// # Errors
    /// The [`Abrupt`] the call ended with; a JS exception that escapes the
    /// function is [`Abrupt::Throw`].
    pub fn call(&mut self, callee: Value, this: Value, args: &[Value]) -> Result<Value, Abrupt> {
        let kind = self.heap.obj(callee).map(|o| o.kind);
        match kind {
            Some(ObjKind::Native(i)) => {
                let r = self.invoke_native(i, callee, this, args, Value::UNDEFINED);
                self.report_heap_limit(r)
            }
            Some(ObjKind::Bound(i)) => {
                let b = self.bound_fn(i)?;
                let mut all = b.args;
                all.extend_from_slice(args);
                self.call(b.target, b.this, &all)
            }
            Some(ObjKind::Closure { code, .. }) => {
                let saved = (self.fp, self.pc, self.cur, self.top);
                let entered = self.enter_closure(callee, code, this, args, None, KIND_PLAIN);
                let result = match entered {
                    Ok(()) => self.execute(),
                    Err(e) => Err(e),
                };
                (self.fp, self.pc, self.cur, self.top) = saved;
                result
            }
            _ => Err(self.type_error("not a function")),
        }
    }

    pub(crate) fn native(&self, i: u32) -> Result<(NativeFn, bool), Abrupt> {
        usize::try_from(i)
            .ok()
            .and_then(|i| self.natives.get(i))
            .copied()
            .ok_or(Abrupt::Internal("native index"))
    }

    /// Runs native `i`, which is function object `callee`, with `new_target`
    /// the constructor for a `new` and `undefined` for a call; the previous
    /// active function and new target come back afterwards.
    pub(crate) fn invoke_native(
        &mut self,
        i: u32,
        callee: Value,
        this: Value,
        args: &[Value],
        new_target: Value,
    ) -> Result<Value, Abrupt> {
        let (f, _) = self.native(i)?;
        // Natives nest on the host stack (`join` of an array that holds
        // itself): a bound keeps that from overflowing it.
        if self.native_depth >= self.native_limit {
            return Err(self.range_error("Maximum call stack size exceeded"));
        }
        let saved = (self.active, self.new_target);
        (self.active, self.new_target) = (callee, new_target);
        self.native_depth = self.native_depth.saturating_add(1);
        let r = f(self, this, args);
        self.native_depth = self.native_depth.saturating_sub(1);
        (self.active, self.new_target) = saved;
        r
    }

    /// The function object of the running native: the callee a native does
    /// not otherwise know (one native serves several constructors).
    #[must_use]
    pub fn active_function(&self) -> Value {
        self.active
    }

    /// `NewTarget` of the running native: `undefined` when it was called, the
    /// constructor when it was constructed.
    #[must_use]
    pub fn new_target(&self) -> Value {
        self.new_target
    }

    /// An intrinsic of the realm, `undefined` until it is installed.
    #[must_use]
    pub fn intrinsic(&self, which: Intrinsic) -> Value {
        self.intrinsics
            .get(which as usize)
            .copied()
            .unwrap_or(Value::UNDEFINED)
    }

    /// Installs an intrinsic.
    pub fn set_intrinsic(&mut self, which: Intrinsic, v: Value) {
        if let Some(slot) = self.intrinsics.get_mut(which as usize) {
            *slot = v;
        }
    }

    pub(crate) fn code_of(&self, callee: Value) -> Result<usize, Abrupt> {
        match self.heap.obj(callee).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => {
                usize::try_from(code).map_err(|_| Abrupt::Internal("code index"))
            }
            _ => Err(Abrupt::Internal("frame callee is not a closure")),
        }
    }

    pub(crate) fn bound_fn(&self, i: u32) -> Result<BoundFn, Abrupt> {
        usize::try_from(i)
            .ok()
            .and_then(|i| self.bound.get(i))
            .cloned()
            .ok_or(Abrupt::Internal("bound function index"))
    }

    fn func(&self, code: usize) -> Result<&LoadedFn, Abrupt> {
        self.codes.get(code).ok_or(Abrupt::Internal("code index"))
    }

    pub(crate) fn set_frame(&mut self, fp: usize, pc: usize, cur: usize) -> Result<(), Abrupt> {
        let f = self.func(cur)?;
        let size =
            frame_size(f.code.nparams, f.code.nregs).ok_or(Abrupt::Internal("frame size"))?;
        let top = fp.checked_add(size).ok_or(Abrupt::Internal("frame top"))?;
        (self.fp, self.pc, self.cur, self.top) = (fp, pc, cur, top);
        Ok(())
    }

    /// Pushes a frame for closure `callee` (code `code`) on top of the
    /// running frame (`spec::Op::Call`'s `pushed_region`), and makes it the
    /// running one. `ret` is the caller's call op, or `None` for an entry from
    /// outside the loop.
    pub(crate) fn enter_closure(
        &mut self,
        callee: Value,
        code: u32,
        this: Value,
        args: &[Value],
        ret: Option<usize>,
        frame_kind: u32,
    ) -> Result<(), Abrupt> {
        let code = usize::try_from(code).map_err(|_| Abrupt::Internal("code index"))?;
        let (kind, strict, nparams, nregs, reads_this) = {
            let f = self.func(code)?;
            (
                f.code.kind,
                f.code.strict,
                f.code.nparams,
                f.code.nregs,
                f.reads_this,
            )
        };
        if frame_kind == KIND_PLAIN && matches!(kind, FunctionKind::Class | FunctionKind::Derived) {
            return Err(self.type_error("Class constructor cannot be invoked without 'new'"));
        }
        // §10.2.1.2 OrdinaryCallBindThis: a sloppy function's `this` is the
        // global object for undefined and null; a primitive's wrapper object
        // needs the wrapper constructors (not yet). A function with no
        // `GetThis` never reads the `this` it binds (only `GetThis` reads a
        // plain frame's header slot; an arrow or eval code reads its home
        // function's `this` through a binding that function's `GetThis`
        // fills), and ToObject runs no code, so the coercion is skipped there:
        // the same frame a compiled call writes (`Vm::fast_callable`).
        let this = if strict || kind == FunctionKind::Arrow || !reads_this {
            this
        } else if matches!(
            this.decode(),
            clazel_js_heap::value::Decoded::Undefined | clazel_js_heap::value::Decoded::Null
        ) {
            self.global
        } else if self.heap.is_object(this) {
            this
        } else {
            // Step 6.b: ToObject(thisArgument), the wrapper object.
            self.to_object(this)?
        };
        // A generator's, async function's or async generator's frame is
        // suspendable (`crate::suspend`); an async function's starts with its
        // promise (AsyncFunctionStart §27.7.5.1†).
        let (frame_kind, suspendable) = self.suspendable_entry(code, frame_kind)?;
        self.charge()?;
        let size = frame_size(nparams, nregs).ok_or(Abrupt::Internal("frame size"))?;
        let ret_value = match ret {
            Some(pc) => pack_ret(self.fp, pc),
            None => Value::raw(RET_NONE),
        };
        let Some(ret_value) = ret_value else {
            return Err(self.range_error("Maximum call stack size exceeded"));
        };
        let argc = u32::try_from(args.len()).unwrap_or(u32::MAX >> 4);
        let argc_slot = enc_argc(argc.min(0x0FFF_FFFF), frame_kind)
            .ok_or(Abrupt::Internal("argument count"))?;
        let base = self.top;
        if self.codes.get(code).is_some_and(|f| f.needs_args) {
            self.host.entry_args.insert(base, args.to_vec());
        }
        let header = [callee, this, argc_slot, ret_value];
        if self.region.push_frame(base, size, header) == Err(FrameError::Overflow) {
            return Err(self.range_error("Maximum call stack size exceeded"));
        }
        for (i, a) in args
            .iter()
            .take(usize::try_from(nparams).unwrap_or(0))
            .enumerate()
        {
            let r = u32::try_from(i).map_err(|_| Abrupt::Internal("argument index"))?;
            self.region.set_reg(base, r, *a)?;
        }
        self.set_frame(base, 0, code)?;
        self.suspendable_entered(base, suspendable);
        if let Some(f) = self.codes.get_mut(code) {
            f.entries = f.entries.saturating_add(1);
        }
        Ok(())
    }

    /// The termination check (phase-7.md, "Limits and stopping"): at every
    /// back-edge and call.
    pub(crate) fn charge(&mut self) -> Result<(), Abrupt> {
        if self.terminator.is_set() || self.budget == 0 {
            return Err(Abrupt::Terminated);
        }
        self.budget = self.budget.saturating_sub(1);
        Ok(())
    }

    // -----------------------------------------------------------------
    // The loop
    // -----------------------------------------------------------------

    /// Runs the running frame (which has no caller in the region) until it
    /// returns, unwinding exceptions through the frames above it.
    ///
    /// An op that runs out of heap ([`Abrupt::OutOfMemory`]: the byte or cell
    /// limit, or a string past its length limit) throws a `RangeError`
    /// instead, which a `catch` can see (phase-7.md 7.19); see
    /// [`Vm::heap_limit_error`].
    ///
    /// Every entry but the outermost is a re-entry from inside an op or a
    /// native (a callback of `forEach`, the `toString` that ToPrimitive
    /// calls), which takes host stack as a native does. The entries are
    /// counted, and one more than [`Vm::set_native_depth_limit`] allows is a
    /// `RangeError` (phase-7.md 7.19): so a native that calls back into JS
    /// can run at the limit, and a chain of calls through ops alone (`'' +
    /// o` in `o.toString`) is bounded too.
    pub(crate) fn execute(&mut self) -> Result<Value, Abrupt> {
        if self.reentry_depth > self.native_limit {
            return Err(self.range_error("Maximum call stack size exceeded"));
        }
        self.reentry_depth = self.reentry_depth.saturating_add(1);
        let r = self.execute_loop();
        self.reentry_depth = self.reentry_depth.saturating_sub(1);
        r
    }

    /// The loop of [`Vm::execute`].
    fn execute_loop(&mut self) -> Result<Value, Abrupt> {
        loop {
            self.offer_tier();
            let stepped = self.step();
            match self.report_heap_limit(stepped) {
                Ok(Flow::Continue) => {}
                Ok(Flow::Done(v)) => return Ok(v),
                Err(Abrupt::Throw(v)) => match self.unwind(v)? {
                    Unwound::Caught => {}
                    Unwound::Escaped => return Err(Abrupt::Throw(v)),
                    Unwound::Done(r) => return Ok(r),
                },
                Err(e) => return Err(e),
            }
        }
    }

    /// Offers the op boundary to the compiled tier, if one is installed: it
    /// may run the running frame's function from `pc`, and leaves `pc` at the
    /// op the interpreter runs next. Only the frame is handed over.
    fn offer_tier(&mut self) {
        // A call the tier made runs its callee next: offer that too.
        while self.offer_tier_once() {}
    }

    /// One [`Tier::run`]; whether it made a call that is now running.
    fn offer_tier_once(&mut self) -> bool {
        let Some(tier) = self.tier.as_mut() else {
            return false;
        };
        let Some(f) = self.codes.get(self.cur) else {
            return false;
        };
        let Some(size) = frame_size(f.code.nparams, f.code.nregs) else {
            return false;
        };
        let (Ok(code), Ok(pc)) = (u32::try_from(self.cur), u32::try_from(self.pc)) else {
            return false;
        };
        let stopped = self.terminator.is_set();
        // A call needs one step of the budget after every back-edge.
        let may_call = !stopped && self.budget > 0 && !f.calls.is_empty();
        let back_edge_budget = if stopped {
            0
        } else if may_call {
            self.budget.saturating_sub(1)
        } else {
            self.budget
        };
        if may_call {
            // Room for a callee's frame, as far as the region's limit allows
            // (the slots past the running frame are not live).
            let want = self
                .fp
                .saturating_add(size)
                .saturating_add(TIER_CALL_ROOM)
                .min(self.region.limit());
            let _ = self.region.ensure(want);
        }
        let room = self
            .region
            .len()
            .saturating_sub(self.fp)
            .min(size.saturating_add(TIER_CALL_ROOM));
        if room < size {
            return false;
        }
        let Some(frame) = self.region.window_mut(self.fp, room) else {
            return false;
        };
        let at = TierFrame {
            code,
            pc,
            entries: f.entries,
            back_edges: f.back_edges,
            back_edge_budget,
            function: &f.code,
            consts: &f.consts,
            fp: self.fp,
            frame,
            may_call,
            ics: &f.ics,
            calls: &f.calls,
            props: self.heap.prop_regions(),
        };
        let Some(ran) = tier.run(at) else {
            return false;
        };
        let Ok(next) = usize::try_from(ran.pc) else {
            return false;
        };
        self.pc = next;
        // The back-edges the code took, charged as `Loop` charges them.
        let taken = ran.back_edges.min(back_edge_budget);
        self.budget = self.budget.saturating_sub(taken);
        if let Some(f) = self.codes.get_mut(self.cur) {
            f.back_edges = f.back_edges.saturating_add(taken);
        }
        ran.call && may_call && self.tier_call(size)
    }

    /// The tier stopped at a `Call` with the callee's frame written after
    /// the running one (`size` slots): enter it as `enter_closure` would
    /// have, if the callee is still the site's cached one, a closure the
    /// fast call takes, and the [`Terminator`] and the budget allow the call
    /// (`charge`). Otherwise the interpreter runs the `Call`, as if the tier
    /// had not called.
    fn tier_call(&mut self, size: usize) -> bool {
        let Some(nb) = self.fp.checked_add(size) else {
            return false;
        };
        let Some(Ok(op_site)) = self
            .codes
            .get(self.cur)
            .and_then(|f| f.call_site.get(self.pc).copied().flatten())
            .map(usize::try_from)
        else {
            return false;
        };
        let Ok(callee) = self.region.get(nb.saturating_add(HDR_CALLEE)) else {
            return false;
        };
        let Some(ObjKind::Closure { code, .. }) = self.heap.obj(callee).map(|o| o.kind) else {
            return false;
        };
        let Ok(code) = usize::try_from(code) else {
            return false;
        };
        let cached = self
            .codes
            .get(self.cur)
            .and_then(|f| f.calls.get(op_site))
            .is_some_and(|e| e.callee == callee.bits() && usize::try_from(e.code) == Ok(code));
        if !cached || self.fast_callable(code).is_none() {
            return false;
        }
        if self.charge().is_err() {
            return false;
        }
        if self.set_frame(nb, 0, code).is_err() {
            return false;
        }
        self.suspendable_entered(nb, None);
        if let Some(f) = self.codes.get_mut(code) {
            f.entries = f.entries.saturating_add(1);
        }
        true
    }

    /// Counts the reason a call of `callee` with `argc` arguments is or is
    /// not one compiled code makes ([`CallCensus`]).
    fn count_call(&mut self, callee: Value, argc: u32) {
        let c = &mut self.call_census;
        let code = match self.heap.obj(callee).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => usize::try_from(code).ok(),
            _ => None,
        };
        let Some(f) = code.and_then(|c| self.codes.get(c)) else {
            c.not_closure = c.not_closure.saturating_add(1);
            return;
        };
        let k = f.code.kind;
        let n = if !matches!(
            k,
            FunctionKind::Normal | FunctionKind::Arrow | FunctionKind::Method
        ) || f.code.flavor != Flavor::Plain
        {
            &mut c.kind
        } else if !(f.code.strict || k == FunctionKind::Arrow) && f.reads_this {
            &mut c.sloppy_this
        } else if f.needs_args {
            &mut c.arguments
        } else if argc > f.code.nparams {
            &mut c.extra_args
        } else if f.code.nparams.saturating_add(f.code.nregs) > TIER_CALL_SLOTS {
            if f.code.nparams.saturating_add(f.code.nregs) <= 64 {
                c.slots_to_64 = c.slots_to_64.saturating_add(1);
            }
            &mut c.too_many_slots
        } else {
            if !(f.code.strict || k == FunctionKind::Arrow) {
                c.fast_sloppy = c.fast_sloppy.saturating_add(1);
            }
            &mut c.fast
        };
        *n = n.saturating_add(1);
    }

    /// The parameter and register counts of code `code`, if a call of a
    /// closure of it takes the fast path (`spec::FnInfo::fast_callable`):
    /// `enter_closure` would push a plain frame and nothing else, with no
    /// `this` coercion (strict, arrow, or no `GetThis`), no `arguments`
    /// object or rest parameter, not a class constructor, generator or async
    /// function.
    pub(crate) fn fast_callable(&self, code: usize) -> Option<(u32, u32)> {
        let f = self.codes.get(code)?;
        let kind_ok = matches!(
            f.code.kind,
            FunctionKind::Normal | FunctionKind::Arrow | FunctionKind::Method
        );
        let this_ok = f.code.strict || f.code.kind == FunctionKind::Arrow || !f.reads_this;
        let ok = kind_ok && this_ok && f.code.flavor == Flavor::Plain && !f.needs_args;
        ok.then_some((f.code.nparams, f.code.nregs))
    }

    /// Records the callee of the running `Call` op in its site's cache
    /// entry, when a tier is installed and it is a closure the fast call
    /// takes; empties the entry otherwise.
    fn note_call(&mut self, callee: Value, argc: u32) {
        if self.tier.is_none() {
            return;
        }
        self.count_call(callee, argc);
        let entry = match self.heap.obj(callee).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => usize::try_from(code)
                .ok()
                .and_then(|c| self.fast_callable(c))
                .map(|(nparams, nregs)| CallEntry {
                    callee: callee.bits(),
                    code,
                    nparams,
                    nregs,
                }),
            _ => None,
        };
        let pc = self.pc;
        if let Some(f) = self.codes.get_mut(self.cur)
            && let Some(Some(site)) = f.call_site.get(pc).copied()
            && let Ok(site) = usize::try_from(site)
            && let Some(e) = f.calls.get_mut(site)
        {
            if entry.is_some() && e.callee == callee.bits() {
                let c = &mut self.call_census;
                c.fast_cached = c.fast_cached.saturating_add(1);
            }
            *e = entry.unwrap_or_default();
        }
    }

    /// Unwinds a thrown value: caught by a handler (the running frame and `pc`
    /// are now the handler's), or by an async function's or async generator's
    /// frame, which settles its promise and returns (`crate::suspend`), or
    /// left the entry frame.
    fn unwind(&mut self, exc: Value) -> Result<Unwound, Abrupt> {
        loop {
            let pc = u32::try_from(self.pc).map_err(|_| Abrupt::Internal("pc"))?;
            let target = self
                .func(self.cur)?
                .code
                .handlers
                .iter()
                .find(|h| h.start <= pc && pc < h.end)
                .map(|h| h.target);
            if let Some(t) = target {
                self.exception = exc;
                let target = usize::try_from(t).map_err(|_| Abrupt::Internal("pc"))?;
                self.pc = target;
                return Ok(Unwound::Caught);
            }
            match self.suspendable_throw(exc)? {
                Some(Flow::Continue) => return Ok(Unwound::Caught),
                Some(Flow::Done(v)) => return Ok(Unwound::Done(v)),
                None => {}
            }
            match self.pop_frame()? {
                Some(()) => {}
                None => return Ok(Unwound::Escaped),
            }
        }
    }

    /// Pops the running frame to its caller, at the caller's call op. `None`
    /// if the frame has no caller in the region.
    fn pop_frame(&mut self) -> Result<Option<()>, Abrupt> {
        let ret = unpack_ret(self.region.header(self.fp, HDR_RET)?)
            .ok_or(Abrupt::Internal("return address"))?;
        match ret {
            Ret::None => Ok(None),
            Ret::Caller { base, pc } => {
                let callee = self.region.header(base, HDR_CALLEE)?;
                let code = self.code_of(callee)?;
                self.set_frame(base, pc, code)?;
                Ok(Some(()))
            }
        }
    }

    fn do_return(&mut self, v: Value) -> Result<Flow, Abrupt> {
        let (_, kind) = crate::frame::dec_argc(self.region.header(self.fp, HDR_ARGC)?)
            .ok_or(Abrupt::Internal("argument count slot"))?;
        // [[Construct]] §10.2.2 step 10 and 11: a base constructor's result is
        // the value returned if it is an object, else `this`.
        let v = match kind {
            KIND_PLAIN => v,
            KIND_CONSTRUCT if self.heap.is_object(v) => v,
            KIND_CONSTRUCT => self.region.header(self.fp, crate::frame::HDR_THIS)?,
            _ => return self.suspendable_return(v),
        };
        self.return_to_caller(v)
    }

    /// Leaves the running frame with `v`: to the caller's call op, whose
    /// destination register receives `v`, or out of the loop for a frame with
    /// no caller in the region.
    pub(crate) fn return_to_caller(&mut self, v: Value) -> Result<Flow, Abrupt> {
        let ret = unpack_ret(self.region.header(self.fp, HDR_RET)?)
            .ok_or(Abrupt::Internal("return address"))?;
        match ret {
            Ret::None => Ok(Flow::Done(v)),
            Ret::Caller { base, pc } => {
                let callee = self.region.header(base, HDR_CALLEE)?;
                let code = self.code_of(callee)?;
                let dst = match self.func(code)?.code.instrs.get(pc) {
                    Some(
                        Instr::Call { dst, .. }
                        | Instr::New { dst, .. }
                        | Instr::CallSpread { dst, .. }
                        | Instr::NewSpread { dst, .. },
                    ) => *dst,
                    _ => return Err(Abrupt::Internal("return address is not a call op")),
                };
                self.region.set_reg(base, dst, v)?;
                self.set_frame(base, pc.saturating_add(1), code)?;
                Ok(Flow::Continue)
            }
        }
    }

    fn fetch(&self) -> Result<Instr, Abrupt> {
        self.func(self.cur)?
            .code
            .instrs
            .get(self.pc)
            .cloned()
            .ok_or(Abrupt::Internal("pc past the end of the function"))
    }

    pub(crate) fn r(&self, r: u32) -> Result<Value, Abrupt> {
        Ok(self.region.reg(self.fp, r)?)
    }

    pub(crate) fn w(&mut self, r: u32, v: Value) -> Result<(), Abrupt> {
        Ok(self.region.set_reg(self.fp, r, v)?)
    }

    pub(crate) fn konst(&self, k: u32) -> Result<ConstVal, Abrupt> {
        let i = usize::try_from(k).map_err(|_| Abrupt::Internal("constant index"))?;
        self.func(self.cur)?
            .consts
            .get(i)
            .copied()
            .ok_or(Abrupt::Internal("constant index"))
    }

    pub(crate) fn key_const(&self, k: u32) -> Result<Key, Abrupt> {
        let i = usize::try_from(k).map_err(|_| Abrupt::Internal("constant index"))?;
        self.func(self.cur)?
            .keys
            .get(i)
            .copied()
            .flatten()
            .ok_or(Abrupt::Internal("property name constant is not a string"))
    }

    pub(crate) fn strict(&self) -> bool {
        self.codes.get(self.cur).is_some_and(|f| f.code.strict)
    }

    /// The call of `Call` and `CallSpread`: `f` with `this` `t` and the
    /// arguments; the result goes to register `dst`. True if a closure's
    /// frame was entered (its return writes `dst`), false if the call
    /// finished.
    fn call_op(&mut self, dst: u32, f: Value, t: Value, vals: Vec<Value>) -> Result<bool, Abrupt> {
        let (mut f, mut t, mut vals) = (f, t, vals);
        // §10.4.1.1 [[Call]] of a bound function: the target, with the bound
        // `this` and the bound arguments first.
        while let Some(ObjKind::Bound(i)) = self.heap.obj(f).map(|o| o.kind) {
            let b = self.bound_fn(i)?;
            f = b.target;
            t = b.this;
            let mut all = b.args;
            all.extend_from_slice(&vals);
            vals = all;
        }
        match self.heap.obj(f).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => {
                self.enter_closure(f, code, t, &vals, Some(self.pc), KIND_PLAIN)?;
                Ok(true)
            }
            Some(ObjKind::Native(i)) => {
                self.charge()?;
                let v = self.invoke_native(i, f, t, &vals, Value::UNDEFINED)?;
                self.w(dst, v)?;
                Ok(false)
            }
            _ => {
                let t = self.type_of(f);
                let t = self.string_text(t).unwrap_or_default();
                Err(self.type_error(&format!("{t} is not a function")))
            }
        }
    }

    /// Runs one op of the running frame.
    pub(crate) fn step(&mut self) -> Result<Flow, Abrupt> {
        let ins = self.fetch()?;
        let mut next = self.pc.saturating_add(1);
        macro_rules! target {
            ($t:expr) => {
                usize::try_from($t).map_err(|_| Abrupt::Internal("jump target"))?
            };
        }
        macro_rules! arith {
            ($dst:expr, $a:expr, $b:expr, $f:path, $op:expr) => {{
                let (x, y) = (self.r($a)?, self.r($b)?);
                let v = match (num(x), num(y)) {
                    (Some(p), Some(q)) => $f(p, q),
                    _ => self.arith_slow($op, x, y)?,
                };
                self.w($dst, v)?;
            }};
        }
        macro_rules! compare {
            ($dst:expr, $a:expr, $b:expr, $f:path, $op:expr) => {{
                let (x, y) = (self.r($a)?, self.r($b)?);
                let v = match (num(x), num(y)) {
                    (Some(p), Some(q)) => $f(p, q),
                    _ => self.relational($op, x, y)?,
                };
                self.w($dst, Value::boolean(v))?;
            }};
        }
        match ins {
            // --- Core ---
            Instr::Nop => {}
            Instr::Move { dst, src } => {
                let v = self.r(src)?;
                self.w(dst, v)?;
            }
            Instr::LoadConst { dst, k } => match self.konst(k)? {
                ConstVal::Value(v) => self.w(dst, v)?,
                ConstVal::Unsupported(what) => return Err(Abrupt::NotYet(what.into())),
                ConstVal::Record => return Err(Abrupt::Internal("LoadConst of a record")),
            },
            Instr::LoadInt { dst, imm } => self.w(dst, Value::int32(imm))?,
            Instr::LoadUndefined { dst } => self.w(dst, Value::UNDEFINED)?,
            Instr::LoadNull { dst } => self.w(dst, Value::NULL)?,
            Instr::LoadBool { dst, flag } => self.w(dst, Value::boolean(flag))?,
            Instr::LoadHole { dst } => self.w(dst, Value::HOLE)?,
            Instr::GetThis { dst } => {
                let v = self.region.header(self.fp, crate::frame::HDR_THIS)?;
                self.w(dst, v)?;
            }
            Instr::GetCallee { dst } => {
                let v = self.region.header(self.fp, HDR_CALLEE)?;
                self.w(dst, v)?;
            }
            Instr::GetArgc { dst } => {
                let (argc, _) = crate::frame::dec_argc(self.region.header(self.fp, HDR_ARGC)?)
                    .ok_or(Abrupt::Internal("argument count slot"))?;
                let argc = i32::try_from(argc).map_err(|_| Abrupt::Internal("argument count"))?;
                self.w(dst, Value::int32(argc))?;
            }
            Instr::GetException { dst } => {
                let v = self.exception;
                self.w(dst, v)?;
            }
            Instr::Jump { target } => next = target!(target),
            Instr::JumpIfUndefined { src, target } => {
                if self.r(src)? == Value::UNDEFINED {
                    next = target!(target);
                }
            }
            Instr::JumpIfNotUndefined { src, target } => {
                if self.r(src)? != Value::UNDEFINED {
                    next = target!(target);
                }
            }
            Instr::JumpIfNullish { src, target } => {
                let v = self.r(src)?;
                if v == Value::UNDEFINED || v == Value::NULL {
                    next = target!(target);
                }
            }
            Instr::JumpIfNotNullish { src, target } => {
                let v = self.r(src)?;
                if v != Value::UNDEFINED && v != Value::NULL {
                    next = target!(target);
                }
            }

            // --- Guarded: Numbers ---
            Instr::Add { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let v = match (num(x), num(y)) {
                    (Some(p), Some(q)) => numeric::add(p, q),
                    _ => self.add_slow(x, y)?,
                };
                self.w(dst, v)?;
            }
            Instr::Sub { dst, a, b } => arith!(dst, a, b, numeric::sub, ArithOp::Sub),
            Instr::Mul { dst, a, b } => arith!(dst, a, b, numeric::mul, ArithOp::Mul),
            Instr::Div { dst, a, b } => arith!(dst, a, b, numeric::div, ArithOp::Div),
            Instr::Mod { dst, a, b } => arith!(dst, a, b, numeric::rem, ArithOp::Mod),
            Instr::BitAnd { dst, a, b } => arith!(dst, a, b, numeric::bit_and, ArithOp::BitAnd),
            Instr::BitOr { dst, a, b } => arith!(dst, a, b, numeric::bit_or, ArithOp::BitOr),
            Instr::BitXor { dst, a, b } => arith!(dst, a, b, numeric::bit_xor, ArithOp::BitXor),
            Instr::Shl { dst, a, b } => arith!(dst, a, b, numeric::shl, ArithOp::Shl),
            Instr::Shr { dst, a, b } => arith!(dst, a, b, numeric::shr, ArithOp::Shr),
            Instr::UShr { dst, a, b } => arith!(dst, a, b, numeric::ushr, ArithOp::UShr),
            Instr::Exp { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let (p, q) = (self.coerce_number(x)?, self.coerce_number(y)?);
                self.w(
                    dst,
                    Value::double(numeric::exponentiate(p.to_f64(), q.to_f64())),
                )?;
            }
            Instr::Neg { dst, src } => {
                let n = self.number_in_reg(src)?;
                self.w(dst, numeric::neg(n))?;
            }
            Instr::Inc { dst, src } => {
                let n = self.number_in_reg(src)?;
                self.w(dst, numeric::inc(n))?;
            }
            Instr::Dec { dst, src } => {
                let n = self.number_in_reg(src)?;
                self.w(dst, numeric::dec(n))?;
            }
            Instr::BitNot { dst, src } => {
                let n = self.number_in_reg(src)?;
                self.w(dst, numeric::bit_not(n))?;
            }
            Instr::Lt { dst, a, b } => compare!(dst, a, b, numeric::lt, Rel::Lt),
            Instr::Le { dst, a, b } => compare!(dst, a, b, numeric::le, Rel::Le),
            Instr::Gt { dst, a, b } => compare!(dst, a, b, numeric::gt, Rel::Gt),
            Instr::Ge { dst, a, b } => compare!(dst, a, b, numeric::ge, Rel::Ge),
            Instr::StrictEq { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let v = self.strict_equals(x, y);
                self.w(dst, Value::boolean(v))?;
            }
            Instr::StrictNe { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let v = self.strict_equals(x, y);
                self.w(dst, Value::boolean(!v))?;
            }
            Instr::LooseEq { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let v = self.loose_equals(x, y)?;
                self.w(dst, Value::boolean(v))?;
            }
            Instr::LooseNe { dst, a, b } => {
                let (x, y) = (self.r(a)?, self.r(b)?);
                let v = self.loose_equals(x, y)?;
                self.w(dst, Value::boolean(!v))?;
            }
            Instr::Not { dst, src } => {
                let v = self.r(src)?;
                let t = self.to_boolean(v);
                self.w(dst, Value::boolean(!t))?;
            }
            Instr::ToNumeric { dst, src } | Instr::ToNumber { dst, src } => {
                let v = self.r(src)?;
                let n = self.coerce_number(v)?;
                let out = match n {
                    Num::I(i) => Value::int32(i),
                    Num::D(d) => Value::double(d),
                };
                self.w(dst, out)?;
            }
            Instr::JumpIfTrue { cond, target } => {
                let v = self.r(cond)?;
                if self.to_boolean(v) {
                    next = target!(target);
                }
            }
            Instr::JumpIfFalse { cond, target } => {
                let v = self.r(cond)?;
                if !self.to_boolean(v) {
                    next = target!(target);
                }
            }
            Instr::Loop { target } => {
                self.charge()?;
                if let Some(f) = self.codes.get_mut(self.cur) {
                    f.back_edges = f.back_edges.saturating_add(1);
                }
                next = target!(target);
            }
            Instr::ThrowIfHole { src } => {
                if self.r(src)? == Value::HOLE {
                    return Err(
                        self.reference_error("Cannot access a binding before initialization")
                    );
                }
            }

            // --- Properties ---
            Instr::GetProp { dst, obj, key, ic } => {
                let base = self.r(obj)?;
                let v = match self.ic_get(base, ic) {
                    Some(v) => v,
                    None => {
                        let key = self.key_const(key)?;
                        self.get_property(base, key, Some(ic))?
                    }
                };
                self.w(dst, v)?;
            }
            Instr::SetProp { obj, key, val, ic } => {
                let base = self.r(obj)?;
                let v = self.r(val)?;
                if !self.ic_set(base, ic, v) {
                    let key = self.key_const(key)?;
                    self.set_property(base, key, v, Some(ic))?;
                }
            }
            Instr::GetElem { dst, obj, idx } => {
                let (base, k) = (self.r(obj)?, self.r(idx)?);
                let v = self.get_element(base, k)?;
                self.w(dst, v)?;
            }
            Instr::SetElem { obj, idx, val } => {
                let (base, k, v) = (self.r(obj)?, self.r(idx)?, self.r(val)?);
                let key = self.coerce_property_key(k)?;
                self.set_property(base, key, v, None)?;
            }
            // CreateDataPropertyOrThrow (§7.3.7†): a class field named
            // `prototype` of a class, or a field of a frozen object, throws.
            Instr::DefineProp { obj, key, val } => {
                let (o, v) = (self.r(obj)?, self.r(val)?);
                let key = self.key_const(key)?;
                self.create_data_property_or_throw(o, key, v)?;
            }
            Instr::DefineElem { obj, idx, val } => {
                let (o, k, v) = (self.r(obj)?, self.r(idx)?, self.r(val)?);
                // An elision is the hole: no property.
                if v != Value::HOLE {
                    let key = self.coerce_property_key(k)?;
                    self.create_data_property_or_throw(o, key, v)?;
                }
            }
            // ArrayCreate(0), §10.4.2.2†: `len` is only a capacity hint (the
            // elements are ordinary properties of the shape).
            Instr::NewArray { dst, len: _ } => {
                let a = self.array_create(0.0, None)?;
                self.w(dst, a)?;
            }
            // `delete obj[idx]`, §13.5.1.2† step 5: ToObject(base), then
            // `[[Delete]]`; false is a TypeError in strict code.
            Instr::DeleteProp { dst, obj, idx } => {
                let (base, k) = (self.r(obj)?, self.r(idx)?);
                let o = self.to_object(base)?;
                let key = self.coerce_property_key(k)?;
                let ok = self.delete_property(o, key)?;
                if !ok && self.strict() {
                    let name = self.key_text(key);
                    return Err(self.type_error(&format!("Cannot delete property '{name}'")));
                }
                self.w(dst, Value::boolean(ok))?;
            }
            Instr::SetLiteralProto { obj, val } => {
                let (o, v) = (self.r(obj)?, self.r(val)?);
                if v == Value::NULL || self.heap.is_object(v) {
                    self.heap
                        .obj_mut(o)
                        .ok_or(Abrupt::Internal("SetLiteralProto on a non-object"))?
                        .proto = v;
                }
            }
            Instr::InstanceOf { dst, a, b } => {
                let (v, target) = (self.r(a)?, self.r(b)?);
                let r = self.instance_of(v, target)?;
                self.w(dst, Value::boolean(r))?;
            }
            Instr::HasProperty { dst, a, b } => {
                let (k, o) = (self.r(a)?, self.r(b)?);
                if !self.heap.is_object(o) {
                    return Err(
                        self.type_error("Cannot use 'in' operator to search in a non-object")
                    );
                }
                let key = self.coerce_property_key(k)?;
                let found = self.heap.find(o, key)?.is_some();
                self.w(dst, Value::boolean(found))?;
            }
            Instr::NewObject { dst } => {
                let proto = self.atoms.object_proto;
                let o = self.heap.new_object(proto, ObjKind::Plain)?;
                self.w(dst, o)?;
            }

            // --- Environments and closures ---
            Instr::NewEnv { dst, parent, size } => {
                let p = self.r(parent)?;
                let n = usize::try_from(size).map_err(|_| Abrupt::OutOfMemory)?;
                let e = self.heap.alloc(crate::heap::Cell::Env(crate::heap::Env {
                    parent: p,
                    slots: vec![Value::HOLE; n],
                }))?;
                self.w(dst, e)?;
            }
            Instr::GetEnvSlot { dst, env, idx } => {
                let e = self.r(env)?;
                let i = usize::try_from(idx).map_err(|_| Abrupt::Internal("env slot"))?;
                let v = self
                    .heap
                    .env(e)
                    .and_then(|e| e.slots.get(i))
                    .copied()
                    .ok_or(Abrupt::Internal("GetEnvSlot on a bad environment"))?;
                self.w(dst, v)?;
            }
            Instr::SetEnvSlot { env, idx, src } => {
                let (e, v) = (self.r(env)?, self.r(src)?);
                let i = usize::try_from(idx).map_err(|_| Abrupt::Internal("env slot"))?;
                *self
                    .heap
                    .env_mut(e)
                    .and_then(|e| e.slots.get_mut(i))
                    .ok_or(Abrupt::Internal("SetEnvSlot on a bad environment"))? = v;
            }
            Instr::GetEnvParent { dst, env } => {
                let e = self.r(env)?;
                let p = self
                    .heap
                    .env(e)
                    .map(|e| e.parent)
                    .ok_or(Abrupt::Internal("GetEnvParent on a bad environment"))?;
                self.w(dst, p)?;
            }
            Instr::GetCalleeEnv { dst } => {
                let callee = self.region.header(self.fp, HDR_CALLEE)?;
                let env = match self.heap.obj(callee).map(|o| o.kind) {
                    Some(ObjKind::Closure { env, .. }) => env,
                    _ => return Err(Abrupt::Internal("GetCalleeEnv without a closure")),
                };
                self.w(dst, env)?;
            }
            Instr::NewClosure { dst, func, env } => {
                let e = self.r(env)?;
                let base = self.func(self.cur)?.base;
                let code = base
                    .checked_add(func)
                    .ok_or(Abrupt::Internal("function index"))?;
                let code = usize::try_from(code).map_err(|_| Abrupt::Internal("function index"))?;
                let c = self.new_closure(code, e)?;
                self.w(dst, c)?;
            }

            // --- Calls ---
            Instr::Call {
                dst,
                callee,
                this,
                args,
                argc,
            } => {
                let f = self.r(callee)?;
                let t = self.r(this)?;
                let mut vals = Vec::with_capacity(usize::try_from(argc).unwrap_or(0));
                for i in 0..argc {
                    let reg = args
                        .checked_add(i)
                        .ok_or(Abrupt::Internal("argument register"))?;
                    vals.push(self.r(reg)?);
                }
                self.note_call(f, argc);
                if self.call_op(dst, f, t, vals)? {
                    return Ok(Flow::Continue);
                }
            }
            // `f(...xs)`: the compiler collected the arguments in an array
            // (§13.3.8.1† ArgumentListEvaluation); then as `Call`.
            Instr::CallSpread {
                dst,
                callee,
                this,
                args,
            } => {
                let f = self.r(callee)?;
                let t = self.r(this)?;
                let arr = self.r(args)?;
                let vals = self.spread_arguments(arr)?;
                if self.call_op(dst, f, t, vals)? {
                    return Ok(Flow::Continue);
                }
            }
            // `new f(...xs)`: EvaluateNew §13.3.5.1.1† steps 5 and 6 with
            // the arguments of the array.
            Instr::NewSpread { dst, callee, args } => {
                let f = self.r(callee)?;
                let arr = self.r(args)?;
                let vals = self.spread_arguments(arr)?;
                match self.construct(f, &vals, Some(self.pc))? {
                    Some(v) => self.w(dst, v)?,
                    None => return Ok(Flow::Continue),
                }
            }
            // --- Iteration ---
            Instr::GetIterator { dst, src } => {
                let v = self.r(src)?;
                let rec = self.get_iterator(v)?;
                self.w(dst, rec)?;
            }
            Instr::IterNext { value, done, iter } => {
                let rec = self.r(iter)?;
                let step = self.iterator_step_value(rec)?;
                self.w(done, Value::boolean(step.is_none()))?;
                self.w(value, step.unwrap_or(Value::UNDEFINED))?;
            }
            Instr::IterClose { iter } => {
                let rec = self.r(iter)?;
                self.iterator_close(rec)?;
            }
            Instr::CopyDataProperties {
                obj,
                src,
                excl,
                nexcl,
            } => {
                let (target, source) = (self.r(obj)?, self.r(src)?);
                let mut excluded = Vec::new();
                for i in 0..nexcl {
                    let reg = excl
                        .checked_add(i)
                        .ok_or(Abrupt::Internal("excluded key register"))?;
                    let kv = self.r(reg)?;
                    excluded.push(self.coerce_property_key(kv)?);
                }
                self.copy_data_properties(target, source, &excluded)?;
            }
            Instr::ThrowIfNotObject { src } => {
                let v = self.r(src)?;
                if !self.heap.is_object(v) {
                    return Err(self.type_error("Iterator result is not an object"));
                }
            }
            Instr::ToObject { dst, src } => {
                let v = self.r(src)?;
                let o = self.to_object(v)?;
                self.w(dst, o)?;
            }
            // The Object Environment Record of a `with` statement or of a
            // sloppy function's variable object, and `delete` of a global
            // (`crate::eval`).
            Instr::WithHas { dst, obj, key } => {
                let (o, key) = (self.r(obj)?, self.key_const(key)?);
                let found = self.with_has(o, key)?;
                self.w(dst, Value::boolean(found))?;
            }
            Instr::WithGet {
                dst,
                obj,
                key,
                strict,
            } => {
                let (o, key) = (self.r(obj)?, self.key_const(key)?);
                let v = self.with_get(o, key, strict)?;
                self.w(dst, v)?;
            }
            Instr::WithSet {
                obj,
                key,
                val,
                strict,
            } => {
                let (o, key, v) = (self.r(obj)?, self.key_const(key)?, self.r(val)?);
                self.with_set(o, key, v, strict)?;
            }
            Instr::WithDelete { dst, obj, key } => {
                let (o, key) = (self.r(obj)?, self.key_const(key)?);
                let ok = self.with_delete(o, key)?;
                self.w(dst, Value::boolean(ok))?;
            }
            Instr::DeleteGlobal { dst, key } => {
                let key = self.key_const(key)?;
                let ok = self.delete_global(key)?;
                self.w(dst, Value::boolean(ok))?;
            }
            // A call of `eval` that may be a direct eval (`crate::eval`).
            Instr::DirectEval {
                dst,
                callee,
                this,
                args,
                argc,
                env,
                k,
            } => {
                let (f, t, e) = (self.r(callee)?, self.r(this)?, self.r(env)?);
                let mut vals = Vec::with_capacity(usize::try_from(argc).unwrap_or(0));
                for i in 0..argc {
                    let reg = args
                        .checked_add(i)
                        .ok_or(Abrupt::Internal("argument register"))?;
                    vals.push(self.r(reg)?);
                }
                self.charge()?;
                let v = self.direct_eval(f, t, &vals, e, k)?;
                self.w(dst, v)?;
            }
            Instr::DirectEvalSpread {
                dst,
                callee,
                this,
                args,
                env,
                k,
            } => {
                let (f, t, e) = (self.r(callee)?, self.r(this)?, self.r(env)?);
                let arr = self.r(args)?;
                let vals = self.spread_arguments(arr)?;
                self.charge()?;
                let v = self.direct_eval(f, t, &vals, e, k)?;
                self.w(dst, v)?;
            }
            Instr::ForInIterator { dst, src } => {
                let v = self.r(src)?;
                let rec = self.for_in_iterator(v)?;
                self.w(dst, rec)?;
            }
            Instr::New {
                dst,
                callee,
                args,
                argc,
            } => {
                let f = self.r(callee)?;
                let mut vals = Vec::with_capacity(usize::try_from(argc).unwrap_or(0));
                for i in 0..argc {
                    let reg = args
                        .checked_add(i)
                        .ok_or(Abrupt::Internal("argument register"))?;
                    vals.push(self.r(reg)?);
                }
                match self.construct(f, &vals, Some(self.pc))? {
                    // A native constructor finished at once.
                    Some(v) => self.w(dst, v)?,
                    // A frame was entered; its return writes `dst`.
                    None => return Ok(Flow::Continue),
                }
            }
            Instr::Return { src } => {
                let v = self.r(src)?;
                return self.do_return(v);
            }

            // --- Globals ---
            Instr::GetGlobal { dst, key, ic: _ } => {
                let key = self.key_const(key)?;
                let v = self.get_global(key, true)?;
                self.w(dst, v)?;
            }
            Instr::GetGlobalOrUndefined { dst, key } => {
                let key = self.key_const(key)?;
                let v = self.get_global(key, false)?;
                self.w(dst, v)?;
            }
            Instr::SetGlobal { key, src, ic: _ } => {
                let key = self.key_const(key)?;
                let v = self.r(src)?;
                self.set_global(key, v)?;
            }
            Instr::DeclareGlobals { k } => self.declare_globals(k)?,
            // MakeMethod (§10.2.7†) records [[HomeObject]], which `super`
            // property access reads (`GetSuperBase`).
            Instr::SetHomeObject { func, obj } => {
                let (f, o) = (self.r(func)?, self.r(obj)?);
                self.host.class.home_objects.insert(f, o);
            }
            Instr::ClassSetup {
                ctor,
                proto,
                heritage,
                derived,
            } => {
                let (c, h) = (self.r(ctor)?, self.r(heritage)?);
                let p = self.class_setup(c, h, derived)?;
                self.w(proto, p)?;
            }
            Instr::SetInstanceInit { ctor, init } => {
                let (c, i) = (self.r(ctor)?, self.r(init)?);
                self.host.class.instance_inits.insert(c, i);
            }
            Instr::InitInstance { obj, func } => {
                let (o, f) = (self.r(obj)?, self.r(func)?);
                self.initialize_instance(o, f)?;
            }
            Instr::SuperCall {
                dst,
                func,
                newtarget,
                this,
                args,
                argc,
            } => {
                let mut vals = Vec::with_capacity(usize::try_from(argc).unwrap_or(0));
                for i in 0..argc {
                    let reg = args
                        .checked_add(i)
                        .ok_or(Abrupt::Internal("argument register"))?;
                    vals.push(self.r(reg)?);
                }
                let (f, nt, t) = (self.r(func)?, self.r(newtarget)?, self.r(this)?);
                let v = self.super_call(f, nt, t, &vals)?;
                self.w(dst, v)?;
            }
            Instr::SuperCallSpread {
                dst,
                func,
                newtarget,
                this,
                args,
            } => {
                let arr = self.r(args)?;
                let vals = self.spread_arguments(arr)?;
                let (f, nt, t) = (self.r(func)?, self.r(newtarget)?, self.r(this)?);
                let v = self.super_call(f, nt, t, &vals)?;
                self.w(dst, v)?;
            }
            Instr::GetSuperBase { dst, func } => {
                let f = self.r(func)?;
                let v = self.super_base(f)?;
                self.w(dst, v)?;
            }
            Instr::GetSuper {
                dst,
                base,
                key,
                this,
            } => {
                let (b, k, t) = (self.r(base)?, self.r(key)?, self.r(this)?);
                let v = self.get_super(b, k, t)?;
                self.w(dst, v)?;
            }
            Instr::SetSuper {
                base,
                key,
                val,
                this,
            } => {
                let (b, k, v, t) = (self.r(base)?, self.r(key)?, self.r(val)?, self.r(this)?);
                self.set_super(b, k, v, t)?;
            }
            Instr::GetNewTarget { dst } => {
                let v = self.current_new_target()?;
                self.w(dst, v)?;
            }
            Instr::ConstructResult { dst, val, this } => {
                let (v, t) = (self.r(val)?, self.r(this)?);
                let r = self.construct_result(v, t)?;
                self.w(dst, r)?;
            }
            Instr::NewPrivateName { dst, k } => {
                let desc = match self.konst(k)? {
                    ConstVal::Value(v) => v,
                    _ => {
                        return Err(Abrupt::Internal(
                            "NewPrivateName of a constant that is no string",
                        ));
                    }
                };
                let n = self.new_private_name(desc)?;
                self.w(dst, n)?;
            }
            Instr::GetPrivate { dst, obj, name } => {
                let (o, n) = (self.r(obj)?, self.r(name)?);
                let v = self.private_get(o, n)?;
                self.w(dst, v)?;
            }
            Instr::SetPrivate { obj, name, val } => {
                let (o, n, v) = (self.r(obj)?, self.r(name)?, self.r(val)?);
                self.private_set(o, n, v)?;
            }
            Instr::DefinePrivate {
                obj,
                name,
                val,
                form,
            } => {
                let (o, n, v) = (self.r(obj)?, self.r(name)?, self.r(val)?);
                self.define_private(o, n, v, form)?;
            }
            Instr::HasPrivate { dst, name, obj } => {
                let (n, o) = (self.r(name)?, self.r(obj)?);
                let r = self.has_private(n, o)?;
                self.w(dst, Value::boolean(r))?;
            }
            // DefineMethodProperty (§15.4.5†) for a method (form 0):
            // SetFunctionName(closure, key), §10.2.9†, then
            // DefinePropertyOrThrow(homeObject, key, PropertyDescriptor {
            // [[Value]]: closure, [[Writable]]: true, [[Enumerable]]:
            // enumerable, [[Configurable]]: true }).
            Instr::DefineMethod {
                obj,
                key,
                func,
                form: 0,
                enumerable,
            } => {
                let (o, k, f) = (self.r(obj)?, self.r(key)?, self.r(func)?);
                let name = self.function_name_for_key(k)?;
                let pk = self.coerce_property_key(k)?;
                let kn = self.atoms.k_name;
                self.heap.define(f, kn, name, Attrs(Attrs::CONFIGURABLE))?;
                let desc = crate::props::PropDesc {
                    value: Some(f),
                    writable: Some(true),
                    enumerable: Some(enumerable),
                    configurable: Some(true),
                    ..crate::props::PropDesc::default()
                };
                self.define_property_or_throw(o, pk, &desc)?;
            }
            // The getter (form 1) and setter (form 2) of MethodDefinition
            // evaluation (§15.4.5†): SetFunctionName(closure, propKey, "get" or
            // "set") (§10.2.9† step 5), then DefinePropertyOrThrow(object,
            // propKey, PropertyDescriptor { [[Get]] or [[Set]]: closure,
            // [[Enumerable]]: enumerable, [[Configurable]]: true }).
            Instr::DefineMethod {
                obj,
                key,
                func,
                form: form @ (1 | 2),
                enumerable,
            } => {
                let (o, k, f) = (self.r(obj)?, self.r(key)?, self.r(func)?);
                let base_name = self.function_name_for_key(k)?;
                let pk = self.coerce_property_key(k)?;
                let base_units: Vec<u16> = match self.heap.string(base_name) {
                    Some(s) => s.units().collect(),
                    None => Vec::new(),
                };
                let mut units: Vec<u16> = if form == 1 { "get " } else { "set " }
                    .encode_utf16()
                    .collect();
                units.extend(base_units);
                let name = JsString::from_units(&units).map_err(|_| Abrupt::OutOfMemory)?;
                let name = self.heap.new_string(name)?;
                let kn = self.atoms.k_name;
                self.heap.define(f, kn, name, Attrs(Attrs::CONFIGURABLE))?;
                let desc = crate::props::PropDesc {
                    get: (form == 1).then_some(f),
                    set: (form == 2).then_some(f),
                    enumerable: Some(enumerable),
                    configurable: Some(true),
                    ..crate::props::PropDesc::default()
                };
                self.define_property_or_throw(o, pk, &desc)?;
            }
            Instr::InitGlobalLexical { key, src } => {
                let key = self.key_const(key)?;
                let v = self.r(src)?;
                match self.global_lex.get_mut(&key) {
                    Some(entry) => entry.0 = v,
                    None => {
                        return Err(Abrupt::Internal("InitGlobalLexical of an undeclared name"));
                    }
                }
            }

            // --- Conversions and the rest of the handler ops ---
            Instr::TypeOf { dst, src } => {
                let v = self.r(src)?;
                let s = self.type_of(v);
                self.w(dst, s)?;
            }
            Instr::ToPropertyKey { dst, src } => {
                let v = self.r(src)?;
                let s = self.property_key_value(v)?;
                self.w(dst, s)?;
            }
            Instr::ToString { dst, src } => {
                let v = self.r(src)?;
                let s = self.coerce_string_value(v)?;
                self.w(dst, s)?;
            }
            Instr::Throw { src } => {
                let v = self.r(src)?;
                return Err(Abrupt::Throw(v));
            }
            Instr::ThrowError { kind, msg } => {
                let text = match self.konst(msg)? {
                    ConstVal::Value(v) => self.heap.string(v).map(JsString::to_string_lossy),
                    _ => None,
                }
                .unwrap_or_default();
                return Err(self.throw_kind(kind, &text));
            }
            // RegExpCreate (§22.2.3.1†) for a regular expression literal
            // (§13.2.7.3† step 3): `%RegExp%` makes the object.
            Instr::NewRegExp { dst, k } => {
                let v = self.new_regexp(k)?;
                self.w(dst, v)?;
            }
            // CreateUnmappedArgumentsObject §10.4.4.6† and
            // CreateMappedArgumentsObject §10.4.4.7† (see `crate::host`),
            // and the rest parameter's array (§15.1.3† step 4.b).
            Instr::CreateUnmappedArguments { dst } => {
                let v = self.create_arguments_object(true)?;
                self.w(dst, v)?;
            }
            Instr::CreateMappedArguments { dst, .. } => {
                let v = self.create_arguments_object(false)?;
                self.w(dst, v)?;
            }
            Instr::CreateRestArray { dst, from } => {
                let v = self.create_rest_array(from)?;
                self.w(dst, v)?;
            }
            // Generators, async functions and the iteration ops of `yield*`
            // and `for await` (`crate::suspend`).
            other => {
                return match self.step_suspend(&other)? {
                    Some(flow) => Ok(flow),
                    None => Err(Abrupt::NotYet(op_name(&other))),
                };
            }
        }
        self.pc = next;
        Ok(Flow::Continue)
    }
}

/// The binary operators whose slow path is ToNumeric on both sides.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ArithOp {
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    UShr,
}

impl ArithOp {
    pub(crate) fn apply(self, a: Num, b: Num) -> Value {
        match self {
            ArithOp::Sub => numeric::sub(a, b),
            ArithOp::Mul => numeric::mul(a, b),
            ArithOp::Div => numeric::div(a, b),
            ArithOp::Mod => numeric::rem(a, b),
            ArithOp::BitAnd => numeric::bit_and(a, b),
            ArithOp::BitOr => numeric::bit_or(a, b),
            ArithOp::BitXor => numeric::bit_xor(a, b),
            ArithOp::Shl => numeric::shl(a, b),
            ArithOp::Shr => numeric::shr(a, b),
            ArithOp::UShr => numeric::ushr(a, b),
        }
    }
}

/// The relational operators.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Rel {
    Lt,
    Le,
    Gt,
    Ge,
}

/// The name of an op, for the "not yet implemented" error.
fn op_name(i: &Instr) -> String {
    let dbg = format!("{i:?}");
    dbg.split([' ', '{']).next().unwrap_or("op").to_string()
}

/// The value of a Number constant (see the module header).
fn number_constant(d: f64) -> Value {
    match crate::numeric::narrow(d) {
        Num::I(i) => Value::int32(i),
        Num::D(d) => Value::double(d),
    }
}
