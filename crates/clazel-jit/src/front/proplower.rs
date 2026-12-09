//! The lowerings of `GetProp` and `SetProp` through the inline cache, as
//! spec functions (the statement is [`super::contract::lowers_p`], over
//! [`super::propspec`]'s layout). Each is one [`super::blocks::guarded`]:
//!
//! 1. [`find_ins`]: load the object register into scratch local 1, compute
//!    its arena index's entry offset `32 (v & 0xFFFF_FFFF)` into scratch
//!    local 2, and `bounds_check` its last word against the object table (a
//!    check covers at most 8 bytes in the back ends), exiting to the op's
//!    handler (with no operand, `propspec`'s modelling choice 16)
//!    when there is no such entry;
//! 2. [`hit_ins`]: the cache-hit flag, the `and` of four tests: the entry's
//!    reference word is the register's value ([`ref_test`]), the site's
//!    cache entry is not empty ([`nonempty_test`]), the entry's shape is the
//!    cache's ([`shape_test`]), and the cache's slot is below the entry's
//!    slot count ([`slot_test`]); for a set, a fifth: the entry is not an
//!    array's ([`plain_test`], modelling choice 17);
//! 3. on a hit, the slot's address in the slot store, `w2 + 8 slot`
//!    ([`slot_addr_ins`]), then a load into the destination register (get)
//!    or a store of the value register (set). On a miss, [`super::blocks::gx`]
//!    exits to the handler with `pc`.
//!
//! Every test reads only inside the entry the first check found, or inside
//! the cache table (the site's index is below the table's size), so none of
//! the later bounds checks fails from a related state; their exit code is
//! [`super::lower::bounds_code`].

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// The mask of a reference's arena index (`enc_ref`'s low 32 bits).
pub open spec fn index_mask() -> u64 {
    0xFFFF_FFFF
}

/// Push word `k` of the entry whose byte offset is in scratch local 2.
pub open spec fn tbl_ld(k: nat) -> Seq<lir::Instr> {
    seq![
        lir::Instr::LocalGet(2),
        super::lower::i64c((8 * k) as u64),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 1, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 1, ty: lir::Ty::I64 },
    ]
}

/// Push the word at byte `off` of the cache table.
pub open spec fn ic_ld(off: nat) -> Seq<lir::Instr> {
    seq![
        super::lower::i64c(off as u64),
        lir::Instr::BoundsCheck { region: 3, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 3, ty: lir::Ty::I64 },
    ]
}

/// Step 1: the object register's value into local 1, its entry's offset
/// into local 2, and the check that the entry is in the table (its last
/// word is: `32 i + 24 + 8` within the bound), exiting to
/// handler `h` with no operand if it is not. Leaves the stack empty.
pub open spec fn find_ins(obj: nat, h: js::HandlerId) -> Seq<lir::Instr> {
    super::lower::load_ins(reg_off(obj)) + seq![
        lir::Instr::LocalTee(1),
        super::lower::i64c(index_mask()),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(32),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::LocalTee(2),
        super::lower::i64c(24),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 1, size: 8, code: handler_index(h) },
        lir::Instr::Drop,
    ]
}

/// `i32.and`.
pub open spec fn and32() -> lir::Instr {
    lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And))
}

/// Push whether the entry's reference word is the register's value (in
/// local 1).
pub open spec fn ref_test() -> Seq<lir::Instr> {
    tbl_ld(0) + seq![lir::Instr::LocalGet(1), super::lower::cmp64(lir::ICmp::Eq)]
}

/// With a flag on the stack: `and` it with whether site `ic`'s cache entry
/// is not empty (shape not 0).
pub open spec fn nonempty_test(ic: nat) -> Seq<lir::Instr> {
    ic_ld(16 * ic) + seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne), and32()]
}

/// With a flag on the stack: `and` it with whether the entry's shape bits
/// are the cache entry's shape.
pub open spec fn shape_test(ic: nat) -> Seq<lir::Instr> {
    tbl_ld(1) + seq![
        super::lower::i64c(index_mask()),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
    ] + ic_ld(16 * ic) + seq![super::lower::cmp64(lir::ICmp::Eq), and32()]
}

/// With a flag on the stack: `and` it with whether the cache entry's slot is
/// below the entry's slot count.
pub open spec fn slot_test(ic: nat) -> Seq<lir::Instr> {
    ic_ld(16 * ic + 8) + tbl_ld(3) + seq![super::lower::cmp64(lir::ICmp::LtU), and32()]
}

/// With a flag on the stack: `and` it with whether the entry's array bit
/// (and every bit above the shape) is clear.
pub open spec fn plain_test() -> Seq<lir::Instr> {
    tbl_ld(1) + seq![
        super::lower::i64c(32),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::ShrU)),
        lir::Instr::Un(lir::UnOp::I64Eqz),
        and32(),
    ]
}

/// Step 2: the cache-hit flag of site `ic` (an `i32`). A set also tests that
/// the entry is not an array's (modelling choice 17).
pub open spec fn hit_ins(ic: nat, set: bool) -> Seq<lir::Instr> {
    let common = ref_test() + nonempty_test(ic) + shape_test(ic) + slot_test(ic);
    if set {
        common + plain_test()
    } else {
        common
    }
}

/// Step 3: push the address in the slot store of the slot site `ic` names,
/// bounds-checked for 8 bytes.
pub open spec fn slot_addr_ins(ic: nat) -> Seq<lir::Instr> {
    tbl_ld(2) + ic_ld(16 * ic + 8) + seq![
        super::lower::i64c(8),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 2, size: 8, code: super::lower::bounds_code() },
    ]
}

/// The lowering of `GetProp { dst, obj, ic, .. }` at `pc`.
pub open spec fn lower_get_prop(dst: nat, obj: nat, ic: nat, op: js::Op, pc: nat) -> lir::Instr {
    super::blocks::guarded(
        find_ins(obj, js::op_handler(op)) + hit_ins(ic, false),
        op,
        pc,
        super::run::chain(
            super::lower::store_ins(
                reg_off(dst),
                slot_addr_ins(ic).push(lir::Instr::Load { region: 2, ty: lir::Ty::I64 }),
            ),
        ),
    )
}

/// The lowering of `SetProp { obj, val, ic, .. }` at `pc`.
pub open spec fn lower_set_prop(obj: nat, val: nat, ic: nat, op: js::Op, pc: nat) -> lir::Instr {
    super::blocks::guarded(
        find_ins(obj, js::op_handler(op)) + hit_ins(ic, true),
        op,
        pc,
        super::run::chain(
            (slot_addr_ins(ic) + super::lower::load_ins(reg_off(val))).push(
                lir::Instr::Store { region: 2, ty: lir::Ty::I64 },
            ),
        ),
    )
}

/// The lowering of a property op ([`super::propspec::prop_op`]).
pub open spec fn lower_prop(op: js::Op, pc: nat) -> lir::Instr {
    match op {
        js::Op::GetProp { dst, obj, ic, .. } => lower_get_prop(dst, obj, ic, op, pc),
        js::Op::SetProp { obj, val, ic, .. } => lower_set_prop(obj, val, ic, op, pc),
        _ => lir::Instr::Nop,
    }
}

} // verus!
