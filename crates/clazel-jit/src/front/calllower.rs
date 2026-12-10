//! The lowering of `Call` through the call cache, as spec functions (the
//! statement is [`super::contract::lowers_c`], over [`super::callspec`]).
//! One [`super::blocks::guarded`]:
//!
//! 1. [`call_flag`]: the `and` of the tests that the host lets the code
//!    call, the callee register is the site's cached callee and the entry
//!    is filled, the arguments fit the parameters, the parameter and
//!    register counts are each at most [`super::callspec::max_fill`] and so
//!    is their sum (kept in scratch local 1), and the frame base fits a
//!    return address. A miss exits to the handler with `pc`.
//! 2. [`fit_ins`]: the check that the callee's frame fits region 0, whose
//!    failure exits to the handler with no operand.
//! 3. The callee's frame ([`push_ins`]): the header (the callee, `this`, the
//!    argument count, the return address), the arguments, and `undefined` in
//!    each of the next [`super::callspec::max_fill`] slots that is inside
//!    the frame ([`fill_ins`]); then the frame base in local 0 moves to the
//!    new frame and the code leaves through the call exit.
//!
//! A `Call` whose `pc` or argument count is too large for that is an exit
//! to its handler and nothing else.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Push the word at byte `off` of the call cache.
pub open spec fn cc_ld(off: nat) -> Seq<lir::Instr> {
    seq![
        super::lower::i64c(off as u64),
        lir::Instr::BoundsCheck { region: 4, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 4, ty: lir::Ty::I64 },
    ]
}

/// `i32.and`.
pub open spec fn and32() -> lir::Instr {
    lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And))
}

/// The return address's tag and `pc` part: `enc_raw`'s tag, or'ed with the
/// return address `pack_ret(fp, pc)` once the frame base is shifted in.
pub open spec fn ret_low(pc: nat) -> u64 {
    (0xFFFC_0000_0000_0000u64 | (pc as u64)) as u64
}

/// Step 1: the call-cache hit flag of the `Call` of site `k` whose callee is
/// register `callee` and which passes `argc` arguments; leaves `w2 + w3` in
/// local 1.
pub open spec fn call_flag(k: nat, callee: nat, argc: nat) -> Seq<lir::Instr> {
    let e = super::callspec::site_off(k);
    let m = super::callspec::max_fill() as u64;
    cc_ld(0) + seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne)]
        + super::lower::load_ins(reg_off(callee)) + cc_ld(e) + seq![super::lower::cmp64(lir::ICmp::Eq), and32()]
        + cc_ld(e) + seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne), and32()]
        + seq![super::lower::i64c(argc as u64)] + cc_ld(e + 16) + seq![super::lower::cmp64(lir::ICmp::LeU), and32()]
        + cc_ld(e + 16) + seq![super::lower::i64c(m), super::lower::cmp64(lir::ICmp::LeU), and32()]
        + cc_ld(e + 24) + seq![super::lower::i64c(m), super::lower::cmp64(lir::ICmp::LeU), and32()]
        + cc_ld(e + 16) + cc_ld(e + 24) + seq![
            lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
            lir::Instr::LocalTee(1),
            super::lower::i64c(m),
            super::lower::cmp64(lir::ICmp::LeU),
            and32(),
        ]
        + cc_ld(8) + seq![super::lower::i64c(js::ret_limit() as u64), super::lower::cmp64(lir::ICmp::LtU), and32()]
}

/// Step 2: the callee's frame, `4 + n` slots after the caller's `cs`, fits
/// region 0 (`n` in local 1); exits to handler `h` with no operand if not.
pub open spec fn fit_ins(cs: nat, h: js::HandlerId) -> Seq<lir::Instr> {
    seq![
        lir::Instr::LocalGet(0),
        super::lower::i64c((8 * (cs + js::hdr_slots()) - 8) as u64),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::LocalGet(1),
        super::lower::i64c(8),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 0, size: 8, code: handler_index(h) },
        lir::Instr::Drop,
    ]
}

/// The byte offset from the caller's frame base of slot `j` of the
/// callee's frame, which starts `cs` slots after it.
pub open spec fn new_off(cs: nat, j: nat) -> nat {
    8 * (cs + j)
}

/// The header of the callee's frame.
pub open spec fn header_ins(cs: nat, callee: nat, this: nat, argc: nat, pc: nat) -> Seq<lir::Instr> {
    super::lower::store_ins(new_off(cs, js::hdr_callee()), super::lower::load_ins(reg_off(callee)))
        + super::lower::store_ins(new_off(cs, js::hdr_this()), super::lower::load_ins(reg_off(this)))
        + super::lower::store_ins(
        new_off(cs, js::hdr_argc()),
        seq![super::lower::i64c(js::enc_argc(argc, js::kind_plain()))],
    ) + super::lower::store_ins(
        new_off(cs, js::hdr_ret()),
        cc_ld(8) + seq![
            super::lower::i64c(24),
            lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Shl)),
            super::lower::i64c(ret_low(pc)),
            lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Or)),
        ],
    )
}

/// The first `j` arguments, from registers `args..`.
pub open spec fn args_ins(cs: nat, args: nat, j: nat) -> Seq<lir::Instr>
    decreases j,
{
    if j == 0 {
        Seq::empty()
    } else {
        args_ins(cs, args, (j - 1) as nat) + super::lower::store_ins(
            new_off(cs, js::hdr_slots() + (j - 1) as nat),
            super::lower::load_ins(reg_off(args + (j - 1) as nat)),
        )
    }
}

/// `undefined` in slot `hdr_slots() + j` of the callee's frame if `j` is
/// below `n` (local 1).
pub open spec fn fill_one(cs: nat, j: nat) -> lir::Instr {
    super::run::then(
        super::run::chain(
            seq![super::lower::i64c(j as u64), lir::Instr::LocalGet(1), super::lower::cmp64(lir::ICmp::LtU)],
        ),
        lir::Instr::If(
            super::lower::bt0(),
            Box::new(
                super::run::chain(
                    super::lower::store_ins(new_off(cs, js::hdr_slots() + j), seq![super::lower::i64c(js::UNDEFINED)]),
                ),
            ),
            Box::new(lir::Instr::Nop),
        ),
    )
}

/// The fills of slots `from` to `max_fill() - 1` after the header.
pub open spec fn fill_ins(cs: nat, from: nat) -> Seq<lir::Instr>
    decreases super::callspec::max_fill() - from,
{
    if from >= super::callspec::max_fill() {
        Seq::empty()
    } else {
        seq![fill_one(cs, from)] + fill_ins(cs, from + 1)
    }
}

/// Step 3: the callee's frame, the frame base moved, the call exit.
pub open spec fn push_ins(cs: nat, callee: nat, this: nat, args: nat, argc: nat, pc: nat) -> Seq<lir::Instr> {
    header_ins(cs, callee, this, argc, pc) + args_ins(cs, args, argc) + fill_ins(cs, argc) + seq![
        lir::Instr::LocalGet(0),
        super::lower::i64c((8 * cs) as u64),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::LocalSet(0),
        lir::Instr::Exit(super::callspec::call_code(), Seq::empty()),
    ]
}

/// The lowering of `Call { callee, this, args, argc, .. }` at `pc` of `c`.
pub open spec fn lower_call(c: js::Code, op: js::Op, pc: nat) -> lir::Instr {
    match op {
        js::Op::Call { callee, this, args, argc, .. } => {
            if pc >= js::ret_limit() || argc > super::callspec::max_fill() {
                super::run::chain(super::lower::exit_ins(js::op_handler(op), pc))
            } else {
                let cs = js::frame_size(c);
                super::blocks::guarded(
                    call_flag(super::callspec::call_site(c, pc), callee, argc),
                    op,
                    pc,
                    super::run::chain(fit_ins(cs, js::op_handler(op)) + push_ins(cs, callee, this, args, argc, pc)),
                )
            }
        },
        _ => lir::Instr::Nop,
    }
}

} // verus!
