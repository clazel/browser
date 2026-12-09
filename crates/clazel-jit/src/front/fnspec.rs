//! The **whole-function layout** (jit.md item J.10, third slice): how the
//! per-op lowerings of [`super::lower`] are put together into one LIR body
//! for a bytecode function, how compiled code is entered at an op, and how
//! it tells the host where it stopped. Nothing here runs and nothing is
//! proven; it is the statement the executable compiler
//! ([`super::fnemit`]) is written against (CLAUDE.md rule 3), with its
//! contract in [`super::fncontract`].
//!
//! # Source
//!
//! - **jit.md, "J.10 JS front end"**: "Tiering: compile after N entries or
//!   loop back-edges, with entry at a loop head through the shared frame."
//!   And "Design choices": "Moving between the interpreter and the JIT,
//!   either way, is a jump with no state translation", "Rust does the work
//!   and re-enters at a recorded resume point", "Every jump is direct, or is
//!   the fixed exit", "`br_table` lowers to a bounded sequence of compares
//!   and direct jumps".
//! - **[`super::spec`]**: the relation, the exit protocol, the per-op outcome
//!   ([`super::contract::lowers`]), whose modelling choice 4 leaves "the
//!   whole-function layout" to this slice.
//!
//! # Modelling choices
//!
//! These add to [`super::spec`]'s list.
//!
//! 9. **Bytecode control flow is not structured; LIR's is.** The body is a
//!    nest of `block`s, one per *start* ([`is_start`]): op `0`, every target
//!    of a jump, every op after one that does not only fall through
//!    ([`straight`]), and the end `n` of the code. After the end of the
//!    block of start `i` comes the *segment* of `i`: the ops from it to the
//!    next start, each one's code in turn ([`seg_code`]). A jump forward to a
//!    start is then a `br` out of the blocks in between ([`fwd_label`]): the
//!    label the per-op lowering takes. The innermost block holds the
//!    **dispatch**: a `br_table` on the resume index ([`dispatch`]), so that
//!    entering the body with resume index `i` runs segment `i`.
//! 10. **Compiled code jumps backward only at a `Loop` back-edge, and only
//!     while it has fuel.** The whole body is one LIR `loop` ([`fn_body`]).
//!     A `Loop` op whose target is not after it is compiled as a *back-edge*
//!     ([`back_edge`]): if the fuel local ([`fuel_local`]) is zero it is a
//!     stop at the `Loop` op itself; otherwise it takes one from the fuel,
//!     sets the resume index to the target's ([`resume_index`]) and branches
//!     to the body's loop ([`loop_label`]), whose dispatch then runs the
//!     target's segment. Every other backward jump is a stop ([`stop_code_of`]),
//!     an exit that the host answers by running that op in the interpreter,
//!     which then re-enters at the target, a start. So every run of the body
//!     ends: it takes at most as many back-edges as the fuel it was entered
//!     with, and between two of them it only moves forward. The host enters
//!     with no more fuel than the interpreter's own step budget allows, and
//!     with none when the termination flag is set; it charges the back-edges
//!     the code took to the function's counter and the budget, as the
//!     interpreter's `Loop` would have, and the `Loop` the code stops at runs
//!     in the interpreter, which checks the flag there (phase-7.md, "Limits
//!     and stopping"). An op this crate does not lower
//!     ([`super::lower::lowered`]) is a stop, and so is a handler op, whose
//!     lowering would be its exit and nothing else.
//! 11. **The host learns where the code stopped from local 4.** Every op
//!     that is not [`straight`] first sets local [`pc_local`] to its own
//!     `pc` (an `i64`). Whatever exit it then takes (its handler's, or a
//!     stop), the host reads the `pc` there and runs that op in the
//!     interpreter: an exit's own operand (modelling choice 7) is at a stack
//!     height only the compiler knows, so it is not used. So a function has
//!     [`fn_nlocals`] locals: [`super::spec::nlocals`]'s four, the `pc`, the
//!     resume index (local [`resume_local`]), which the host writes and a
//!     back-edge sets, and the fuel (local [`fuel_local`], modelling choice
//!     10), which the host writes and a back-edge decrements.
//! 12. **Exit types are erased.** The executable instruction type
//!     ([`crate::cfspec::Node`]) gives every operand of an `exit` the type
//!     `i64`, where [`super::lower::exit_ins`] says `i32`. LIR's `eval` reads
//!     only the *number* of operand types of an `exit` ([`lir::eval`],
//!     `Instr::Exit`), so [`erase`] changes no outcome. The compiler's
//!     contract is equality with the erased layout.
//! 13. **Exit codes the host knows.** A stop exits with [`stop_code`]; the
//!     dispatch's default (a resume index that names no start) with
//!     [`bad_resume_code`]. Neither is a handler's index (those are below
//!     105). A failed bounds check exits with
//!     [`super::lower::bounds_code`], which under the relation never happens.
//! 14. **Two doubles take an `f64` fast path, in the layout.** `Add`, `Sub`,
//!     `Mul` and `Div` ([`dbl_op`]) first test whether both operands are
//!     doubles (their tag, `v >> 48`, is below the int32 tag `0xFFF9`; a
//!     frame slot always holds a value, so that is `decode`'s `Double`). If
//!     so the code computes LIR's `f64` operator on their bits, replaces a
//!     NaN result by the canonical NaN (`enc_double`), stores it and leaves
//!     the op ([`dbl_try`]); otherwise it runs the op's lowering (`Add`,
//!     `Sub`, `Mul`), or is a stop (`Div`). It is in the layout, not in
//!     [`super::lower::lower`], so the per-op refinement proofs are about
//!     the int32 lowering alone. **Not proven:** LIR's `f64_add` and the
//!     others are uninterpreted (`clazel-lir`'s modelling choice 6), as are
//!     the semantics' `f64_add_finite` and the rest, so that this path
//!     computes `Number::add` is not stated here; it is what the hardware's
//!     IEEE 754 operation does, and the tests compare it with the
//!     interpreter, which uses the same operation.
//!
//! # What is not here
//!
//! The statement that a run of the whole body refines a *sequence* of
//! `step`s (the composition of [`super::contract::lowers`] over the
//! layout): it needs the relation generalized to [`fn_nlocals`] locals and
//! the label arithmetic of [`fwd_label`], and is the next proof.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

// ============================================================================
// Section: locals and exit codes
// ============================================================================

/// The local the code writes its `pc` to before an op that may exit
/// (modelling choice 11).
pub open spec fn pc_local() -> nat {
    4
}

/// The local the host writes the resume index to before entering
/// (modelling choice 9).
pub open spec fn resume_local() -> nat {
    5
}

/// The local that holds the back-edges the code may still take
/// (modelling choice 10).
pub open spec fn fuel_local() -> nat {
    6
}

/// The number of locals of a compiled function.
pub open spec fn fn_nlocals() -> nat {
    7
}

/// The exit code of a stop (modelling choice 10).
pub open spec fn stop_code() -> nat {
    200
}

/// The exit code of a resume index that names no start.
pub open spec fn bad_resume_code() -> nat {
    1001
}

// ============================================================================
// Section: which ops are compiled
// ============================================================================

/// The op only falls through: its lowering has no exit and no branch.
pub open spec fn straight(op: js::Op) -> bool {
    match op {
        js::Op::Nop => true,
        js::Op::Move { .. } => true,
        js::Op::LoadConst { .. } => true,
        js::Op::LoadInt { .. } => true,
        js::Op::LoadUndefined { .. } => true,
        js::Op::LoadNull { .. } => true,
        js::Op::LoadBool { .. } => true,
        js::Op::LoadHole { .. } => true,
        js::Op::GetThis { .. } => true,
        js::Op::GetCallee { .. } => true,
        _ => false,
    }
}

/// The op at `pc` is compiled with its lowering: the crate lowers it inline
/// (a handler op's lowering is only its exit, which a stop does as well), and
/// a jump only forward (modelling choice 10).
pub open spec fn inline(op: js::Op, pc: nat) -> bool {
    &&& super::lower::lowered(op)
    &&& !(js::op_class(op) is Handler)
    &&& match jump_target(op) {
        Some(t) => t > pc,
        None => true,
    }
}

// ============================================================================
// Section: starts
// ============================================================================

/// `p` is a start of the code `c` (modelling choice 9): `0`, the end, a
/// jump's target, or the op after one that is not [`straight`].
pub open spec fn is_start(c: js::Code, p: nat) -> bool {
    ||| p == 0
    ||| p == c.ops.len()
    ||| (p < c.ops.len() && exists|q: int|
        0 <= q < c.ops.len() && #[trigger] jump_target(c.ops[q]) == Some(p))
    ||| (1 <= p <= c.ops.len() && !straight(c.ops[p - 1]))
}

/// The number of starts below `p`: the index of start `p` among them.
pub open spec fn starts_below(c: js::Code, p: nat) -> nat
    decreases p,
{
    if p == 0 {
        0
    } else if is_start(c, (p - 1) as nat) {
        starts_below(c, (p - 1) as nat) + 1
    } else {
        starts_below(c, (p - 1) as nat)
    }
}

/// The number of starts, the end included.
pub open spec fn nstarts(c: js::Code) -> nat {
    starts_below(c, c.ops.len() + 1)
}

/// The last start at or below `p` (`0` is one).
pub open spec fn start_at_or_below(c: js::Code, p: nat) -> nat
    decreases p,
{
    if p == 0 || is_start(c, p) {
        p
    } else {
        start_at_or_below(c, (p - 1) as nat)
    }
}

/// The label, from the top level of the op at `pc`'s code, of the start `t`
/// after it: the blocks of the starts strictly between `pc`'s segment and
/// `t` are left on the way ([`fn_body`]).
pub open spec fn fwd_label(c: js::Code, pc: nat, t: nat) -> nat {
    (starts_below(c, t) - starts_below(c, pc + 1)) as nat
}

/// The label, from the top level of the op at `pc`'s code, of the body's
/// `loop` ([`fn_body`]): every block of a start after `pc`'s segment is left
/// on the way.
pub open spec fn loop_label(c: js::Code, pc: nat) -> nat {
    (nstarts(c) - starts_below(c, pc + 1)) as nat
}

// ============================================================================
// Section: the code of one op
// ============================================================================

/// `i64.const v`, `local.set x`.
pub open spec fn set_local(x: nat, v: u64) -> lir::Instr {
    super::run::then(super::lower::i64c(v), lir::Instr::LocalSet(x))
}

/// A stop at `pc`: set the `pc` local and exit with [`stop_code`].
pub open spec fn stop_ins(pc: nat) -> lir::Instr {
    super::run::then(
        set_local(pc_local(), pc as u64),
        lir::Instr::Exit(stop_code(), seq![]),
    )
}

/// The exit code of the op at `pc`'s code when it is not [`inline`]: a stop.
pub open spec fn stop_code_of() -> nat {
    stop_code()
}

/// The op at `pc` is a `Loop` back-edge: its target is not after it
/// (modelling choice 10).
pub open spec fn is_back_edge(op: js::Op, pc: nat) -> bool {
    match op {
        js::Op::Loop { target } => target <= pc,
        _ => false,
    }
}

/// The target of a jump op, `0` for any other.
pub open spec fn lbl_target(op: js::Op) -> nat {
    match jump_target(op) {
        Some(t) => t,
        None => 0,
    }
}

/// The code of a back-edge at `pc` to the start `t` (modelling choice 10):
/// set the `pc` local; with no fuel left, a stop (the interpreter runs the
/// `Loop`); otherwise take one from the fuel, set the resume index to `t`'s,
/// and branch to the body's loop, whose dispatch runs `t`'s segment.
pub open spec fn back_edge(c: js::Code, pc: nat, t: nat) -> lir::Instr {
    super::run::chain(
        seq![
            set_local(pc_local(), pc as u64),
            lir::Instr::LocalGet(fuel_local()),
            lir::Instr::Un(lir::UnOp::I64Eqz),
            lir::Instr::If(
                super::lower::bt0(),
                Box::new(lir::Instr::Exit(stop_code(), seq![])),
                Box::new(lir::Instr::Nop),
            ),
            lir::Instr::LocalGet(fuel_local()),
            super::lower::i64c(1),
            lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Sub)),
            lir::Instr::LocalSet(fuel_local()),
            set_local(resume_local(), resume_index(c, t) as u64),
            lir::Instr::Br(loop_label(c, pc)),
        ],
    )
}

// ============================================================================
// Section: the double fast path (modelling choice 14)
// ============================================================================

/// The `f64` operator of an arithmetic op with a double fast path, and its
/// registers `(dst, a, b)`.
pub open spec fn dbl_op(op: js::Op) -> Option<(lir::FBin, nat, nat, nat)> {
    match op {
        js::Op::Add { dst, a, b } => Some((lir::FBin::Add, dst, a, b)),
        js::Op::Sub { dst, a, b } => Some((lir::FBin::Sub, dst, a, b)),
        js::Op::Mul { dst, a, b } => Some((lir::FBin::Mul, dst, a, b)),
        js::Op::Div { dst, a, b } => Some((lir::FBin::Div, dst, a, b)),
        _ => None,
    }
}

/// Push whether scratch local `x` holds a double: its tag is below the int32
/// tag.
pub open spec fn dbl_test(x: nat) -> Seq<lir::Instr> {
    seq![
        lir::Instr::LocalGet(x),
        super::lower::i64c(48),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::ShrU)),
        super::lower::i64c(0xFFF9),
        super::lower::cmp64(lir::ICmp::LtU),
    ]
}

/// Push the value of the `f64` operator `f` on the doubles in locals 1 and
/// 2, its NaN replaced by the canonical one: `select(CANON_NAN, r, r is
/// NaN)`, with `r` in local 3.
pub open spec fn dbl_val(f: lir::FBin) -> Seq<lir::Instr> {
    seq![
        lir::Instr::LocalGet(1),
        lir::Instr::Un(lir::UnOp::F64ReinterpretI64),
        lir::Instr::LocalGet(2),
        lir::Instr::Un(lir::UnOp::F64ReinterpretI64),
        lir::Instr::Bin(lir::BinOp::F64(f)),
        lir::Instr::Un(lir::UnOp::I64ReinterpretF64),
        lir::Instr::LocalSet(3),
        super::lower::i64c(js::CANON_NAN),
        lir::Instr::LocalGet(3),
        lir::Instr::LocalGet(3),
        super::lower::i64c(0x7FFF_FFFF_FFFF_FFFF),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(0x7FF0_0000_0000_0000),
        super::lower::cmp64(lir::ICmp::GtU),
        lir::Instr::Select,
    ]
}

/// The fast path: load the operands; if both are doubles, store the result
/// to `dst` and branch out of the op's block (label 1 from inside the `if`).
pub open spec fn dbl_try(f: lir::FBin, dst: nat, a: nat, b: nat) -> lir::Instr {
    super::run::chain(
        super::lower::operands_ins(a, b) + dbl_test(1) + dbl_test(2) + seq![
            lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And)),
            lir::Instr::If(
                super::lower::bt0(),
                Box::new(
                    super::run::chain(
                        super::lower::store_ins(reg_off(dst), dbl_val(f)).push(lir::Instr::Br(1)),
                    ),
                ),
                Box::new(lir::Instr::Nop),
            ),
        ],
    )
}

/// The code of an op with a double fast path: set the `pc` local, then in a
/// block the fast path and, after it, the op's lowering or a stop. Neither
/// lowering of these ops branches, so the block shifts no label they use.
pub open spec fn dbl_code(c: js::Code, op: js::Op, pc: nat) -> lir::Instr {
    match dbl_op(op) {
        Some((f, dst, a, b)) => super::run::then(
            set_local(pc_local(), pc as u64),
            lir::Instr::Block(
                super::lower::bt0(),
                Box::new(
                    super::run::then(
                        dbl_try(f, dst, a, b),
                        if inline(op, pc) {
                            super::lower::lower(c, op, pc, 0)
                        } else {
                            lir::Instr::Exit(stop_code(), seq![])
                        },
                    ),
                ),
            ),
        ),
        None => lir::Instr::Nop,
    }
}

/// The code of the op at `pc` of `c`: a back-edge ([`back_edge`]); the
/// double fast path and the lowering of an arithmetic op ([`dbl_code`]); or
/// its lowering, with the label of its jump's target, after setting the `pc`
/// local unless it is [`straight`]; or a stop.
pub open spec fn op_code(c: js::Code, pc: nat) -> lir::Instr
    recommends
        pc < c.ops.len(),
{
    let op = c.ops[pc as int];
    let lbl = match jump_target(op) {
        Some(t) => fwd_label(c, pc, t),
        None => 0,
    };
    if is_back_edge(op, pc) {
        back_edge(c, pc, lbl_target(op))
    } else if dbl_op(op) is Some {
        dbl_code(c, op, pc)
    } else if !inline(op, pc) {
        stop_ins(pc)
    } else if straight(op) {
        super::lower::lower(c, op, pc, lbl)
    } else {
        super::run::then(set_local(pc_local(), pc as u64), super::lower::lower(c, op, pc, lbl))
    }
}

/// The segment from `p`: the code of each op from `p` up to the next start,
/// in order. The segment of the end is a stop at it (falling off the end of
/// the code is what the interpreter does there).
pub open spec fn seg_code(c: js::Code, p: nat) -> lir::Instr
    decreases c.ops.len() + 1 - p,
{
    if p >= c.ops.len() {
        stop_ins(p)
    } else if is_start(c, p + 1) {
        op_code(c, p)
    } else {
        super::run::then(op_code(c, p), seg_code(c, p + 1))
    }
}

// ============================================================================
// Section: the body
// ============================================================================

/// The dispatch: `br_table` on the resume index (wrapped to `i32`), whose
/// `i`th label leaves the blocks of starts below `i` and the dispatch's own
/// block, and whose default leaves only the dispatch's block.
pub open spec fn dispatch(c: js::Code) -> lir::Instr {
    super::run::then(
        lir::Instr::LocalGet(resume_local()),
        super::run::then(
            lir::Instr::Un(lir::UnOp::I32WrapI64),
            lir::Instr::BrTable(Seq::new(nstarts(c), |i: int| (i + 1) as nat), 0),
        ),
    )
}

/// The block of start `p`: the blocks of the starts below it, each followed
/// by its segment, around the dispatch. After the block of start `0` comes
/// segment `0`.
pub open spec fn block_of(c: js::Code, p: nat) -> lir::Instr
    decreases p,
    via block_of_decreases
{
    if p == 0 {
        lir::Instr::Block(
            super::lower::bt0(),
            Box::new(
                super::run::then(
                    lir::Instr::Block(super::lower::bt0(), Box::new(dispatch(c))),
                    lir::Instr::Exit(bad_resume_code(), seq![]),
                ),
            ),
        )
    } else {
        let q = start_at_or_below(c, (p - 1) as nat);
        lir::Instr::Block(
            super::lower::bt0(),
            Box::new(super::run::then(block_of(c, q), seg_code(c, q))),
        )
    }
}

/// [`start_at_or_below`] is at or below its argument.
pub proof fn lemma_start_at_or_below(c: js::Code, p: nat)
    ensures
        start_at_or_below(c, p) <= p,
    decreases p,
{
    if p != 0 && !is_start(c, p) {
        lemma_start_at_or_below(c, (p - 1) as nat);
    }
}

/// [`block_of`] terminates: the previous start is below `p`.
#[via_fn]
proof fn block_of_decreases(c: js::Code, p: nat) {
    if p != 0 {
        lemma_start_at_or_below(c, (p - 1) as nat);
    }
}

/// **The body of the compiled function**: a `loop` (the target of every
/// back-edge, modelling choice 10) around the blocks of every start below
/// the end, then the end's segment (a stop at `n`).
pub open spec fn fn_body(c: js::Code) -> lir::Instr {
    lir::Instr::Loop(
        super::lower::bt0(),
        Box::new(super::run::then(block_of(c, c.ops.len()), seg_code(c, c.ops.len()))),
    )
}

/// The resume index the host enters with to run from start `p`.
pub open spec fn resume_index(c: js::Code, p: nat) -> nat {
    starts_below(c, p)
}

// ============================================================================
// Section: erasing exit types (modelling choice 12)
// ============================================================================

/// `i` with every `exit`'s operand types replaced by as many `i64`s.
pub open spec fn erase(i: lir::Instr) -> lir::Instr
    decreases i,
{
    match i {
        lir::Instr::Exit(code, tys) => lir::Instr::Exit(
            code,
            Seq::new(tys.len(), |j: int| lir::Ty::I64),
        ),
        lir::Instr::Then(a, b) => lir::Instr::Then(Box::new(erase(*a)), Box::new(erase(*b))),
        lir::Instr::Block(bt, b) => lir::Instr::Block(bt, Box::new(erase(*b))),
        lir::Instr::Loop(bt, b) => lir::Instr::Loop(bt, Box::new(erase(*b))),
        lir::Instr::If(bt, t, e) => lir::Instr::If(bt, Box::new(erase(*t)), Box::new(erase(*e))),
        _ => i,
    }
}

} // verus!
