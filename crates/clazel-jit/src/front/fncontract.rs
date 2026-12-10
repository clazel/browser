//! What the executable whole-function compiler ([`super::fnemit`]) must
//! satisfy, in terms of [`super::fnspec`] (CLAUDE.md rule 3: written before
//! the compiler).
//!
//! # The statement
//!
//! [`compiles`]`(c, n, starts)` says that the executable instruction `n` is
//! the layout of the bytecode code `c` ([`super::fnspec::fn_body`], with exit
//! types erased, modelling choice 12), and that `starts[p]` is the resume
//! index of `p` exactly when `p` is a start. The host enters only with such
//! an index, and runs in the interpreter the op whose `pc` the code left in
//! local [`super::fnspec::pc_local`].
//!
//! The executable compiler reads `clazel-js-vm`'s executable bytecode
//! (`bytecode::Instr`, with `u32` operands), which has no view to the spec's
//! [`js::Op`]; [`ops_agree`] is the bridge the statement is written over.
//!
//! Two executable cases the spec's `Code` does not have are stops: a
//! `LoadConst` whose constant is not a value (the interpreter fails on it;
//! the spec's pool holds only values), and an op of the executable bytecode
//! that the spec's op list does not have yet.
//!
//! # The verified compiler's statement
//!
//! A verified compiler cannot read `clazel-js-vm`'s executable bytecode
//! (it is not Verus code), so it reads [`XOp`]s, an executable op with a
//! view to [`js::Op`], made from the bytecode by a plain conversion outside
//! the proof. [`compiled`] is [`compiles`] for the code [`code_of`] the ops
//! and the constant pool, plus the number of call sites. Modelling choices
//! (they add to [`super::fnspec`]'s):
//!
//! 17. **An op the compiler does not lower is [`XOp::Other`],** viewed as
//!     [`other_op`], a handler op with no jump target. The layout of such an
//!     op is a stop at it (it is not [`super::fnspec::inline`], not
//!     [`super::fnspec::straight`], not a jump), the same as the layout of
//!     every op the compiler does not lower, so which one it was does not
//!     change [`super::fnspec::fn_body`]: a statement about the body is not a
//!     statement about the op itself, which the interpreter runs.
//! 18. **A `LoadConst` whose constant is not a value is [`XOp::Other`].**
//!     The interpreter fails on it; the spec's pool holds only values. The
//!     pool [`code_of`] takes has a word for each constant, whatever it is
//!     for one that is not a value: no op reads it.
//!
//! # What is not stated (and not proven)
//!
//! - The conversion from `clazel-js-vm`'s bytecode to [`XOp`]s is not
//!   proven to follow the view; it is a `match` with one arm per op.
//! - The executable compiler [`super::fnemit`] is **not proven** to satisfy
//!   [`compiles`]; its tests compare compiled runs with the interpreter.
//!   The safety of running what it emits does not rest on it: every blob
//!   is the back end's proven translation of a `Node`, which the validator
//!   accepts (J.9's theorem), and it is validated again before it is
//!   mapped.
//! - That the body refines a sequence of `step`s: [`super::fnspec`]'s "What is
//!   not here".

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// The bytecode code `c` and the executable ops agree: `ops` is `c.ops`,
/// op by op, under the view `view` (the executable bytecode with `u32`
/// operands as the spec's `nat`s).
pub open spec fn ops_agree(c: js::Code, view: Seq<js::Op>) -> bool {
    view == c.ops
}

/// **The compiler's contract**: `n` is the erased layout of `c`, and
/// `starts` (one entry per `pc`, the end included) gives the resume index of
/// each start and nothing for any other `pc`.
pub open spec fn compiles(c: js::Code, n: lir::Instr, starts: Seq<Option<nat>>) -> bool {
    &&& n == super::fnspec::erase(super::fnspec::fn_body(c))
    &&& starts.len() == c.ops.len() + 1
    &&& forall|p: int|
        0 <= p < starts.len() ==> #[trigger] starts[p] == if super::fnspec::is_start(c, p as nat) {
            Some(super::fnspec::resume_index(c, p as nat))
        } else {
            None
        }
}

/// An op of the executable bytecode as the verified compiler reads it:
/// the ops it lowers, with `u32` operands, and every other op as
/// [`XOp::Other`] (modelling choices 17 and 18). [`vstd::view::View`] is the
/// [`js::Op`] it stands for.
pub enum XOp {
    /// `Nop`.
    Nop,
    /// `Move`.
    Move {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `LoadConst`.
    LoadConst {
        /// The `dst` operand.
        dst: u32,
        /// The `k` operand.
        k: u32,
    },
    /// `LoadInt`.
    LoadInt {
        /// The `dst` operand.
        dst: u32,
        /// The `imm` operand.
        imm: i32,
    },
    /// `LoadUndefined`.
    LoadUndefined {
        /// The `dst` operand.
        dst: u32,
    },
    /// `LoadNull`.
    LoadNull {
        /// The `dst` operand.
        dst: u32,
    },
    /// `LoadBool`.
    LoadBool {
        /// The `dst` operand.
        dst: u32,
        /// The `flag` operand.
        flag: bool,
    },
    /// `LoadHole`.
    LoadHole {
        /// The `dst` operand.
        dst: u32,
    },
    /// `GetThis`.
    GetThis {
        /// The `dst` operand.
        dst: u32,
    },
    /// `GetCallee`.
    GetCallee {
        /// The `dst` operand.
        dst: u32,
    },
    /// `Jump`.
    Jump {
        /// The `target` operand.
        target: u32,
    },
    /// `JumpIfUndefined`.
    JumpIfUndefined {
        /// The `src` operand.
        src: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `JumpIfNotUndefined`.
    JumpIfNotUndefined {
        /// The `src` operand.
        src: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `JumpIfNullish`.
    JumpIfNullish {
        /// The `src` operand.
        src: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `JumpIfNotNullish`.
    JumpIfNotNullish {
        /// The `src` operand.
        src: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `Add`.
    Add {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Sub`.
    Sub {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Mul`.
    Mul {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Div`.
    Div {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Neg`.
    Neg {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `Inc`.
    Inc {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `Dec`.
    Dec {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `BitAnd`.
    BitAnd {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `BitOr`.
    BitOr {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `BitXor`.
    BitXor {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Shl`.
    Shl {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Shr`.
    Shr {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `UShr`.
    UShr {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `BitNot`.
    BitNot {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `Lt`.
    Lt {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Le`.
    Le {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Gt`.
    Gt {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Ge`.
    Ge {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `StrictEq`.
    StrictEq {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `StrictNe`.
    StrictNe {
        /// The `dst` operand.
        dst: u32,
        /// The `a` operand.
        a: u32,
        /// The `b` operand.
        b: u32,
    },
    /// `Not`.
    Not {
        /// The `dst` operand.
        dst: u32,
        /// The `src` operand.
        src: u32,
    },
    /// `JumpIfTrue`.
    JumpIfTrue {
        /// The `cond` operand.
        cond: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `JumpIfFalse`.
    JumpIfFalse {
        /// The `cond` operand.
        cond: u32,
        /// The `target` operand.
        target: u32,
    },
    /// `Loop`.
    Loop {
        /// The `target` operand.
        target: u32,
    },
    /// `GetProp`.
    GetProp {
        /// The `dst` operand.
        dst: u32,
        /// The `obj` operand.
        obj: u32,
        /// The `key` operand.
        key: u32,
        /// The `ic` operand.
        ic: u32,
    },
    /// `SetProp`.
    SetProp {
        /// The `obj` operand.
        obj: u32,
        /// The `key` operand.
        key: u32,
        /// The `val` operand.
        val: u32,
        /// The `ic` operand.
        ic: u32,
    },
    /// `Call`.
    Call {
        /// The `dst` operand.
        dst: u32,
        /// The `callee` operand.
        callee: u32,
        /// The `this` operand.
        this: u32,
        /// The `args` operand.
        args: u32,
        /// The `argc` operand.
        argc: u32,
    },
    /// Any op the compiler does not lower (modelling choice 17), or a
    /// `LoadConst` of a constant that is not a value (18).
    Other,
}

/// The view of [`XOp::Other`]: a handler op with no jump target, whose
/// layout is a stop (modelling choice 17).
pub open spec fn other_op() -> js::Op {
    js::Op::Exp { dst: 0, a: 0, b: 0 }
}

impl vstd::view::View for XOp {
    type V = js::Op;

    open spec fn view(&self) -> js::Op {
        match *self {
            XOp::Nop => js::Op::Nop,
            XOp::Move { dst, src } => js::Op::Move { dst: dst as nat, src: src as nat },
            XOp::LoadConst { dst, k } => js::Op::LoadConst { dst: dst as nat, k: k as nat },
            XOp::LoadInt { dst, imm } => js::Op::LoadInt { dst: dst as nat, imm },
            XOp::LoadUndefined { dst } => js::Op::LoadUndefined { dst: dst as nat },
            XOp::LoadNull { dst } => js::Op::LoadNull { dst: dst as nat },
            XOp::LoadBool { dst, flag } => js::Op::LoadBool { dst: dst as nat, flag },
            XOp::LoadHole { dst } => js::Op::LoadHole { dst: dst as nat },
            XOp::GetThis { dst } => js::Op::GetThis { dst: dst as nat },
            XOp::GetCallee { dst } => js::Op::GetCallee { dst: dst as nat },
            XOp::Jump { target } => js::Op::Jump { target: target as nat },
            XOp::JumpIfUndefined { src, target } => js::Op::JumpIfUndefined {
                src: src as nat,
                target: target as nat,
            },
            XOp::JumpIfNotUndefined { src, target } => js::Op::JumpIfNotUndefined {
                src: src as nat,
                target: target as nat,
            },
            XOp::JumpIfNullish { src, target } => js::Op::JumpIfNullish {
                src: src as nat,
                target: target as nat,
            },
            XOp::JumpIfNotNullish { src, target } => js::Op::JumpIfNotNullish {
                src: src as nat,
                target: target as nat,
            },
            XOp::Add { dst, a, b } => js::Op::Add { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Sub { dst, a, b } => js::Op::Sub { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Mul { dst, a, b } => js::Op::Mul { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Div { dst, a, b } => js::Op::Div { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Neg { dst, src } => js::Op::Neg { dst: dst as nat, src: src as nat },
            XOp::Inc { dst, src } => js::Op::Inc { dst: dst as nat, src: src as nat },
            XOp::Dec { dst, src } => js::Op::Dec { dst: dst as nat, src: src as nat },
            XOp::BitAnd { dst, a, b } => js::Op::BitAnd { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::BitOr { dst, a, b } => js::Op::BitOr { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::BitXor { dst, a, b } => js::Op::BitXor { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Shl { dst, a, b } => js::Op::Shl { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Shr { dst, a, b } => js::Op::Shr { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::UShr { dst, a, b } => js::Op::UShr { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::BitNot { dst, src } => js::Op::BitNot { dst: dst as nat, src: src as nat },
            XOp::Lt { dst, a, b } => js::Op::Lt { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Le { dst, a, b } => js::Op::Le { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Gt { dst, a, b } => js::Op::Gt { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::Ge { dst, a, b } => js::Op::Ge { dst: dst as nat, a: a as nat, b: b as nat },
            XOp::StrictEq { dst, a, b } => js::Op::StrictEq {
                dst: dst as nat,
                a: a as nat,
                b: b as nat,
            },
            XOp::StrictNe { dst, a, b } => js::Op::StrictNe {
                dst: dst as nat,
                a: a as nat,
                b: b as nat,
            },
            XOp::Not { dst, src } => js::Op::Not { dst: dst as nat, src: src as nat },
            XOp::JumpIfTrue { cond, target } => js::Op::JumpIfTrue {
                cond: cond as nat,
                target: target as nat,
            },
            XOp::JumpIfFalse { cond, target } => js::Op::JumpIfFalse {
                cond: cond as nat,
                target: target as nat,
            },
            XOp::Loop { target } => js::Op::Loop { target: target as nat },
            XOp::GetProp { dst, obj, key, ic } => js::Op::GetProp {
                dst: dst as nat,
                obj: obj as nat,
                key: key as nat,
                ic: ic as nat,
            },
            XOp::SetProp { obj, key, val, ic } => js::Op::SetProp {
                obj: obj as nat,
                key: key as nat,
                val: val as nat,
                ic: ic as nat,
            },
            XOp::Call { dst, callee, this, args, argc } => js::Op::Call {
                dst: dst as nat,
                callee: callee as nat,
                this: this as nat,
                args: args as nat,
                argc: argc as nat,
            },
            XOp::Other => other_op(),
        }
    }
}

/// The bytecode code that the ops `ops`, the constant pool `consts`, the
/// parameter, register and inline-cache counts stand for.
pub open spec fn code_of(ops: Seq<XOp>, consts: Seq<u64>, nparams: nat, nregs: nat, nics: nat) -> js::Code {
    js::Code { ops: ops.map_values(|o: XOp| o@), consts, nparams, nregs, nics }
}

/// The resume indexes as the compiler returns them, as `nat`s.
pub open spec fn starts_view(starts: Seq<Option<u32>>) -> Seq<Option<nat>> {
    starts.map_values(
        |s: Option<u32>|
            match s {
                Some(x) => Some(x as nat),
                None => None,
            },
    )
}

/// **The verified compiler's contract**: `body` and `starts` are the layout
/// of the code [`code_of`] the ops and the pool ([`compiles`]), and `sites`
/// is its number of call sites ([`super::callspec::n_sites`]).
pub open spec fn compiled(
    ops: Seq<XOp>,
    consts: Seq<u64>,
    nparams: nat,
    nregs: nat,
    nics: nat,
    body: crate::cfspec::Node,
    starts: Seq<Option<u32>>,
    sites: nat,
) -> bool {
    let c = code_of(ops, consts, nparams, nregs, nics);
    &&& compiles(c, body@, starts_view(starts))
    &&& sites == super::callspec::n_sites(c)
}

} // verus!
