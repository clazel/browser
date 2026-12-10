//! Calls from compiled code (jit.md item J.10, ninth slice): what the
//! lowering of `Call` is about. A call whose callee the site's *call cache*
//! names pushes the callee's frame in the value stack itself, as `step`'s
//! fast path does ([`js::pushed_region`]), and leaves through the *call
//! exit*, after which the host runs the callee (compiled or not) in the new
//! frame. Nothing here runs and nothing is proven; the statement is
//! [`super::contract::lowers_c`], the lowering and its proof come after it
//! (CLAUDE.md rule 3).
//!
//! # Source
//!
//! - **jit.md, "Design choices"**: "JS-to-JS calls push frames in the
//!   region and never use the native stack, so the native stack depth of an
//!   entry is a constant the validator checks." "Generated code never calls
//!   anything. [...] Rust does the work and re-enters at a recorded resume
//!   point." "The JIT's frames are the interpreter's frames."
//! - **phase-7.md, "Limits and stopping"**: the termination check at every
//!   back-edge and call.
//! - **`clazel-js-vm`'s `spec`**: `Call`'s `fast_path` (the callee is a
//!   fast-callable function, the termination flag is clear, the arguments
//!   fit its parameters, the caller's frame base and `pc` fit a return
//!   address, and both frames fit the region) and `fast_step` (the region
//!   with the callee's frame pushed after the caller's, `fp` the new frame's
//!   base, `pc` 0).
//!
//! # Modelling choices
//!
//! These continue [`super::propspec`]'s list (11 to 18).
//!
//! 19. **A call is a transfer, not a call.** Compiled code never calls
//!     anything (jit.md), and one blob holds one function. So the lowering
//!     of a `Call` that takes its fast path writes the callee's frame into
//!     region 0, moves the frame base in local 0 to the new frame, and exits
//!     with [`call_code`] and no operand. The outcome is related to
//!     `step`'s state *after* the call ([`outcome_refines_c`]): the host
//!     then runs the callee from `pc` 0 in that frame, as the interpreter
//!     would after its own `Call`. A `Return` stays an exit to its handler.
//! 20. **The call cache is data, per site.** Region 4 ([`call_region`])
//!     starts with two words the host writes at each entry: [`may_call`]
//!     (non-zero only when the termination flag is clear) and the running
//!     frame's base `fp` ([`fp_word`]), which a return address packs. Then
//!     one 32-byte entry per call site ([`call_site`]: the sites are the
//!     function's `Call` ops in order): the callee value `w0`, its code id
//!     `w1`, and that code's `nparams` `w2` and `nregs` `w3`. An entry whose
//!     `w0` is not 0 names a fast-callable function ([`call_entry_rel`]):
//!     one-way, as the object table is (modelling choice 13).
//! 21. **The new frame's free slots are written one by one, at most
//!     [`max_fill`] of them.** A lowering has no loop, and the callee's
//!     frame size is data (the cache's), so the slots after the arguments
//!     are each written under a test against the entry's `w2 + w3`; a
//!     callee with more than [`max_fill`] parameter and register slots is a
//!     miss, an exit to the handler (by [`handler_complete`]).
//! 22. **The step budget.** The host writes [`may_call`] non-zero only when
//!     the interpreter's step budget would allow the call after every
//!     back-edge the code may take in the same entry, and charges the call
//!     to the budget, and the callee's entry to its tiering counter, as the
//!     interpreter's `Call` would. A call the code does not take (no
//!     permission, a cache miss, frames that do not fit) is an exit to the
//!     handler at the `Call`, where the interpreter checks the flag and the
//!     budget itself. So a run stops at the same op with the JIT off, on or
//!     forced on.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

// ============================================================================
// Section: the region and its words (modelling choices 20 and 22)
// ============================================================================

/// The LIR region of the call cache.
pub open spec fn call_region() -> lir::RegionId {
    4
}

/// The exit code of a call (modelling choice 19): not a handler's index
/// (those are below 105), nor `fnspec`'s stop and bad-resume codes.
pub open spec fn call_code() -> nat {
    202
}

/// The most slots after the header a compiled call writes (modelling
/// choice 21).
pub open spec fn max_fill() -> nat {
    16
}

/// The fuel from which [`super::contract::lowers_c`] speaks: a lowering of
/// `Call` is a chain of a few hundred instructions, longer than the other
/// lowerings' ([`lower_fuel`]). Fuel is only the measure of `eval`'s
/// recursion; compiled code has none.
pub open spec fn call_fuel() -> nat {
    1024
}

/// The little-endian word at byte `off` of the call cache.
pub open spec fn cword(lay: lir::Layout, m: lir::Mem, off: nat) -> nat {
    lir::read_le(m, lay[call_region() as int].base + off, 8)
}

/// Word 0: the host lets the code call.
pub open spec fn may_call(lay: lir::Layout, m: lir::Mem) -> nat {
    cword(lay, m, 0)
}

/// Word 1: the running frame's base.
pub open spec fn fp_word(lay: lir::Layout, m: lir::Mem) -> nat {
    cword(lay, m, 8)
}

/// The byte offset of call site `k`'s entry.
pub open spec fn site_off(k: nat) -> nat {
    16 + 32 * k
}

/// Word `j` (0 to 3) of call site `k`'s entry.
pub open spec fn site_word(lay: lir::Layout, m: lir::Mem, k: nat, j: nat) -> nat {
    cword(lay, m, site_off(k) + 8 * j)
}

/// The number of `Call` ops of `c` before `pc`: the call site of the `Call`
/// at `pc`.
pub open spec fn call_site(c: js::Code, pc: nat) -> nat
    decreases pc,
{
    if pc == 0 {
        0
    } else {
        let before = call_site(c, (pc - 1) as nat);
        if ((pc - 1) as int) < c.ops.len() && c.ops[(pc - 1) as int] is Call {
            before + 1
        } else {
            before
        }
    }
}

/// The number of call sites of `c`.
pub open spec fn n_sites(c: js::Code) -> nat {
    call_site(c, c.ops.len())
}

/// **What a filled entry says** (modelling choice 20): the callee value is
/// a fast-callable function of code `w1`, with `w2` parameters and `w3`
/// registers.
pub open spec fn call_entry_rel(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat) -> bool {
    let w0 = site_word(lay, m, k, 0);
    w0 != 0 ==> match js::call_target(s, w0 as u64) {
        Some(f) => {
            &&& f.code == site_word(lay, m, k, 1)
            &&& f.code < s.codes.len()
            &&& s.codes[f.code as int].nparams == site_word(lay, m, k, 2)
            &&& s.codes[f.code as int].nregs == site_word(lay, m, k, 3)
        },
        None => false,
    }
}

/// **The call-cache relation**: region 4 is apart from region 0 and holds
/// the permission, the frame base and an entry for every call site of the
/// running function.
pub open spec fn call_rel(lay: lir::Layout, s: js::State, m: lir::Mem) -> bool {
    &&& lay.len() >= 5
    &&& (lay[0].base + lay[0].bound <= lay[call_region() as int].base || lay[call_region() as int].base
        + lay[call_region() as int].bound <= lay[0].base)
    &&& lay[call_region() as int].bound == site_off(n_sites(js::cur_code(s)))
    &&& (may_call(lay, m) != 0 ==> !s.terminate)
    &&& fp_word(lay, m) == s.fp
    &&& forall|k: nat| k < n_sites(js::cur_code(s)) ==> #[trigger] call_entry_rel(lay, s, m, k)
}

/// **The state relation for a call**: the frame ([`rel`]) and the call
/// cache.
pub open spec fn rel_c(lay: lir::Layout, s: js::State, st: lir::St) -> bool {
    &&& rel(lay, s, st)
    &&& call_rel(lay, s, st.mem)
}

/// The op is a `Call`.
pub open spec fn call_op(op: js::Op) -> bool {
    op is Call
}

/// What LIR's outcome `o` of a lowering of `Call` must be from `s`: the call
/// exit, from a state related to `step`'s after the call (modelling choice
/// 19), or an exit to the handler from the state as it was, with `pc` or no
/// operand (as [`super::propspec`]'s modelling choice 16).
pub open spec fn outcome_refines_c(lay: lir::Layout, s: js::State, op: js::Op, o: lir::Outcome) -> bool {
    match o {
        lir::Outcome::Exit(c, vals, st2) => {
            if c == call_code() {
                let s2 = js::fast_step(s, op);
                &&& js::fast_path(s, op)
                &&& js::step(s, op) == s2
                &&& vals == Seq::<lir::Val>::empty()
                &&& rel(lay, s2, st2)
            } else {
                &&& c == handler_index(js::op_handler(op))
                &&& (vals == seq![lir::Val::I32(s.pc as u32)] || vals == Seq::<lir::Val>::empty())
                &&& rel_c(lay, s, st2)
                &&& js::handler(js::op_handler(op), s, op) == js::step(s, op)
            }
        },
        _ => false,
    }
}

} // verus!
