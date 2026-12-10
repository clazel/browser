//! The executable whole-function compiler (jit.md J.10, third slice):
//! `clazel-js-vm`'s bytecode for one function → one [`Node`], the layout of
//! [`super::fnspec`], with the per-op lowerings of [`super::lower`] written
//! as executable code, instruction for instruction.
//!
//! **Not proven.** [`compile`] is written to satisfy
//! [`super::fncontract::compiles`]: each builder below is the spec function
//! of the same name, with the same instructions in the same order and the
//! same nesting (a `Seq` built with `+` is a `Vec` built with `extend`; a
//! [`super::run::chain`] is [`chain`]). The proof that they agree is a later
//! slice; until then the evidence is the tests, which run compiled functions
//! against the interpreter. What runs is safe regardless: the back end's
//! translation of any `Node` is accepted by the validator (proven, J.9), and
//! [`crate::jitrt`] validates every blob again before it is mapped.

use crate::cfspec::{MTy, MemOp, Node};
use crate::spec::Op;
use crate::spec::lir::{BinOp, FBin, IBin, ICmp, UnOp, Val};
use clazel_js_vm::bytecode::Instr;

/// The local the code writes its `pc` to (`fnspec::pc_local`).
pub const PC_LOCAL: usize = 4;
/// The local the host writes the resume index to (`fnspec::resume_local`).
pub const RESUME_LOCAL: usize = 5;
/// The local that holds the back-edges the code may still take
/// (`fnspec::fuel_local`).
pub const FUEL_LOCAL: usize = 6;
/// The number of locals (`fnspec::fn_nlocals`).
pub const FN_NLOCALS: usize = 7;
/// The exit code of a stop (`fnspec::stop_code`).
pub const STOP_CODE: u32 = 200;
/// The exit code of a resume index that names no start
/// (`fnspec::bad_resume_code`).
pub const BAD_RESUME_CODE: u32 = 1001;
/// The exit code of a failed bounds check (`lower::bounds_code`).
pub const BOUNDS_CODE: u32 = 1000;

/// The most ops a compiled function may have. The layout nests one block per
/// start, and the back ends translate a nest recursively, so this bounds the
/// host stack the compiler and the back ends use. A larger function stays in
/// the interpreter.
pub const MAX_OPS: usize = 2000;

/// The most starts (and so nested blocks) a compiled function may have.
pub const MAX_STARTS: usize = 400;

// ----------------------------------------------------------------------------
// The value encoding (`clazel-js-vm`'s `spec`).
// ----------------------------------------------------------------------------

const UNDEFINED: u64 = 0xFFFA_0000_0000_0000;
const NULL: u64 = 0xFFFA_0000_0000_0001;
const FALSE: u64 = 0xFFFA_0000_0000_0002;
const TRUE: u64 = 0xFFFA_0000_0000_0003;
const HOLE: u64 = 0xFFFA_0000_0000_0004;
/// `arith::tag_bits`: the int32 tag.
const TAG_BITS: u64 = 0xFFF9_0000_0000_0000;
/// `arith::tag_hi`: `v >> 32` of an int32 value.
const TAG_HI: u64 = 0xFFF9_0000;
/// `unops::min32_word`.
const MIN32_WORD: u64 = 0xFFFF_FFFF_8000_0000;
/// `spec::CANON_NAN`: the one NaN a value holds.
const CANON_NAN: u64 = 0x7FF8_0000_0000_0000;
/// `spec::hdr_slots`.
const HDR_SLOTS: u64 = 4;
/// `spec::hdr_callee`.
const HDR_CALLEE: u64 = 0;
/// `spec::hdr_this`.
const HDR_THIS: u64 = 1;
/// `spec::hdr_argc`.
const HDR_ARGC: u64 = 2;
/// `spec::hdr_ret`.
const HDR_RET: u64 = 3;
/// `callspec::call_code`: the exit of a compiled call.
pub const CALL_CODE: u32 = 202;
/// `callspec::max_fill`: the most parameter and register slots of a callee
/// a compiled call writes.
pub const MAX_FILL: u64 = 16;
/// `spec::ret_limit`.
const RET_LIMIT: u64 = 0xFF_FFFF;
/// `calllower::ret_low`'s tag: `spec::enc_raw`'s.
const RAW_TAG: u64 = 0xFFFC_0000_0000_0000;

/// `spec::enc_int32`.
fn enc_int32(i: i32) -> u64 {
    TAG_BITS | u64::from(i.cast_unsigned())
}

// ----------------------------------------------------------------------------
// Instruction builders: `lower`'s small spec functions.
// ----------------------------------------------------------------------------

fn op(o: Op) -> Node {
    Node::Op(o)
}

fn i64c(n: u64) -> Node {
    op(Op::Const(Val::I64(n)))
}

fn local_get(x: usize) -> Node {
    op(Op::LocalGet(x))
}

fn local_set(x: usize) -> Node {
    op(Op::LocalSet(x))
}

fn local_tee(x: usize) -> Node {
    op(Op::LocalTee(x))
}

fn bin64(b: IBin) -> Node {
    op(Op::Bin(BinOp::I64(b)))
}

fn bin32(b: IBin) -> Node {
    op(Op::Bin(BinOp::I32(b)))
}

fn cmp64(o: ICmp) -> Node {
    op(Op::Bin(BinOp::I64Cmp(o)))
}

fn un(u: UnOp) -> Node {
    op(Op::Un(u))
}

fn then(a: Node, b: Node) -> Node {
    Node::Then(Box::new(a), Box::new(b))
}

/// `run::chain`: right-nested `then`, `nop` for none.
pub fn chain(ins: Vec<Node>) -> Node {
    let mut it = ins.into_iter().rev();
    match it.next() {
        None => op(Op::Nop),
        Some(last) => it.fold(last, |acc, n| then(n, acc)),
    }
}

/// `if` with the empty block type.
fn if_(t: Node, e: Node) -> Node {
    Node::If(Box::new(t), Box::new(e))
}

/// `spec::reg_off`, in bytes; `None` past the frame's reach.
fn reg_off(r: u32) -> Option<u64> {
    HDR_SLOTS.checked_add(u64::from(r))?.checked_mul(8)
}

/// `spec::hdr_off`.
fn hdr_off(k: u64) -> u64 {
    k.saturating_mul(8)
}

/// `lower::addr_ins`.
fn addr_ins(off: u64) -> Vec<Node> {
    vec![
        local_get(0),
        i64c(off),
        bin64(IBin::Add),
        Node::Mem(MemOp::BoundsCheck {
            region: 0,
            size: 8,
            code: BOUNDS_CODE,
        }),
    ]
}

/// `lower::load_ins`.
fn load_ins(off: u64) -> Vec<Node> {
    let mut v = addr_ins(off);
    v.push(Node::Mem(MemOp::Load {
        region: 0,
        ty: MTy::I64,
    }));
    v
}

/// `lower::store_ins`.
fn store_ins(off: u64, val: Vec<Node>) -> Vec<Node> {
    let mut v = addr_ins(off);
    v.extend(val);
    v.push(Node::Mem(MemOp::Store {
        region: 0,
        ty: MTy::I64,
    }));
    v
}

/// `lower::exit_ins`: push `pc`, exit with the handler's code and it.
fn exit_ins(h: u32, pc: u32) -> Vec<Node> {
    vec![op(Op::Const(Val::I32(pc))), Node::Exit(h, 1)]
}

/// `lower::set_const`.
fn set_const(dst: u32, v: u64) -> Option<Vec<Node>> {
    Some(store_ins(reg_off(dst)?, vec![i64c(v)]))
}

/// `lower::jump_if_is`.
fn jump_if_is(src: u32, v: u64, eq: bool, lbl: usize) -> Option<Vec<Node>> {
    let mut l = load_ins(reg_off(src)?);
    l.extend([
        i64c(v),
        cmp64(if eq { ICmp::Eq } else { ICmp::Ne }),
        Node::BrIf(lbl),
    ]);
    Some(l)
}

/// `lower::nullish_rest`.
fn nullish_rest(not_nullish: bool, lbl: usize) -> Vec<Node> {
    let o1 = || if not_nullish { ICmp::Ne } else { ICmp::Eq };
    let comb = if not_nullish { IBin::And } else { IBin::Or };
    vec![
        local_tee(1),
        i64c(UNDEFINED),
        cmp64(o1()),
        local_get(1),
        i64c(NULL),
        cmp64(o1()),
        bin32(comb),
        Node::BrIf(lbl),
    ]
}

/// `lower::tag_test`.
fn tag_test(x: usize) -> Vec<Node> {
    vec![
        local_get(x),
        i64c(32),
        bin64(IBin::ShrU),
        i64c(TAG_HI),
        cmp64(ICmp::Eq),
    ]
}

/// `lower::operands_ins`.
fn operands_ins(a: u32, b: u32) -> Option<Vec<Node>> {
    let mut v = load_ins(reg_off(a)?);
    v.push(local_set(1));
    v.extend(load_ins(reg_off(b)?));
    v.push(local_set(2));
    Some(v)
}

/// `lower::guard1_ins`.
fn guard1_ins() -> Vec<Node> {
    let mut v = tag_test(1);
    v.extend(tag_test(2));
    v.push(bin32(IBin::And));
    v
}

/// `lower::sext_local`.
fn sext_local(x: usize) -> Vec<Node> {
    vec![local_get(x), un(UnOp::I32WrapI64), un(UnOp::I64ExtendI32S)]
}

/// `arith::ibin_of`.
fn ibin_of(k: u32) -> IBin {
    match k {
        0 => IBin::Add,
        1 => IBin::Sub,
        _ => IBin::Mul,
    }
}

/// `lower::compute_ins`.
fn compute_ins(k: u32) -> Vec<Node> {
    let mut v = sext_local(1);
    v.extend(sext_local(2));
    v.extend([bin64(ibin_of(k)), local_set(3)]);
    v
}

/// `lower::fits_ins`.
fn fits_ins() -> Vec<Node> {
    vec![
        local_get(3),
        un(UnOp::I32WrapI64),
        un(UnOp::I64ExtendI32S),
        local_get(3),
        cmp64(ICmp::Eq),
    ]
}

/// `lower::mul_tail_ins`.
fn mul_tail_ins() -> Vec<Node> {
    let mut v = vec![local_get(3), un(UnOp::I64Eqz)];
    v.extend(sext_local(1));
    v.extend(sext_local(2));
    v.extend([bin64(IBin::Or), i64c(0), cmp64(ICmp::LtS)]);
    v.extend([bin32(IBin::And), un(UnOp::I32Eqz), bin32(IBin::And)]);
    v
}

/// `lower::guard2_ins`.
fn guard2_ins(k: u32) -> Vec<Node> {
    let mut v = fits_ins();
    if k == 2 {
        v.extend(mul_tail_ins());
    }
    v
}

/// `lower::tagged_ins`.
fn tagged_ins() -> Vec<Node> {
    vec![
        local_get(3),
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        i64c(TAG_BITS),
        bin64(IBin::Or),
    ]
}

/// `lower::lower_arith`.
fn lower_arith(k: u32, dst: u32, a: u32, b: u32, h: u32, pc: u32) -> Option<Node> {
    let store = chain(store_ins(reg_off(dst)?, tagged_ins()));
    let mut inner = compute_ins(k);
    inner.extend(guard2_ins(k));
    inner.push(if_(store, chain(exit_ins(h, pc))));
    let mut outer = operands_ins(a, b)?;
    outer.extend(guard1_ins());
    outer.push(if_(chain(inner), chain(exit_ins(h, pc))));
    Some(chain(outer))
}

// ----------------------------------------------------------------------------
// `blocks`: the guarded shapes.
// ----------------------------------------------------------------------------

/// `blocks::gx`.
fn gx(h: u32, pc: u32) -> Node {
    if_(op(Op::Nop), chain(exit_ins(h, pc)))
}

/// `blocks::guarded`.
fn guarded(p: Vec<Node>, h: u32, pc: u32, rest: Node) -> Node {
    then(chain(p), then(gx(h, pc), rest))
}

/// `blocks::lower_bin`.
fn lower_bin(val: Vec<Node>, dst: u32, a: u32, b: u32, h: u32, pc: u32) -> Option<Node> {
    let mut p = operands_ins(a, b)?;
    p.extend(guard1_ins());
    Some(guarded(p, h, pc, chain(store_ins(reg_off(dst)?, val))))
}

/// `blocks::un_pre`.
fn un_pre(src: u32, fl: Vec<Node>) -> Option<Vec<Node>> {
    let mut v = load_ins(reg_off(src)?);
    v.push(local_set(1));
    v.extend(fl);
    Some(v)
}

/// `blocks::lower_un`.
fn lower_un(fl: Vec<Node>, val: Vec<Node>, dst: u32, src: u32, h: u32, pc: u32) -> Option<Node> {
    Some(guarded(
        un_pre(src, fl)?,
        h,
        pc,
        chain(store_ins(reg_off(dst)?, val)),
    ))
}

/// `blocks::lower_bin2`.
fn lower_bin2(
    ex: Vec<Node>,
    val: Vec<Node>,
    dst: u32,
    a: u32,
    b: u32,
    h: u32,
    pc: u32,
) -> Option<Node> {
    let mut p = operands_ins(a, b)?;
    p.extend(guard1_ins());
    p.extend(ex);
    Some(guarded(p, h, pc, chain(store_ins(reg_off(dst)?, val))))
}

// ----------------------------------------------------------------------------
// `intcmp`, `bitops`, `unops`, `ushr`, `truth`.
// ----------------------------------------------------------------------------

/// `intcmp::cmp_icmp`.
fn cmp_icmp(k: u32) -> ICmp {
    match k {
        0 => ICmp::LtS,
        1 => ICmp::LeS,
        2 => ICmp::GtS,
        3 => ICmp::GeS,
        4 => ICmp::Eq,
        _ => ICmp::Ne,
    }
}

/// `intcmp::cmp_val`.
fn cmp_val(k: u32) -> Vec<Node> {
    let mut v = sext_local(1);
    v.extend(sext_local(2));
    v.extend([
        cmp64(cmp_icmp(k)),
        un(UnOp::I64ExtendI32U),
        i64c(FALSE),
        bin64(IBin::Add),
    ]);
    v
}

/// `bitops::bit_ibin`.
fn bit_ibin(k: u32) -> IBin {
    match k {
        0 => IBin::And,
        1 => IBin::Or,
        2 => IBin::Xor,
        3 => IBin::Shl,
        _ => IBin::ShrS,
    }
}

/// `bitops::bit_val`.
fn bit_val(k: u32) -> Vec<Node> {
    let mut v = sext_local(1);
    v.extend(sext_local(2));
    if k >= 3 {
        v.extend([i64c(31), bin64(IBin::And)]);
    }
    v.extend([
        bin64(bit_ibin(k)),
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        i64c(TAG_BITS),
        bin64(IBin::Or),
    ]);
    v
}

/// `unops::ne_half`.
fn ne_half(c: u64) -> Vec<Node> {
    vec![
        local_get(1),
        un(UnOp::I32WrapI64),
        un(UnOp::I64ExtendI32S),
        i64c(c),
        cmp64(ICmp::Ne),
        bin32(IBin::And),
    ]
}

/// `unops::un_flag`.
fn un_flag(k: u32) -> Vec<Node> {
    let mut v = tag_test(1);
    match k {
        0 => v.extend(ne_half(0x7FFF_FFFF)),
        1 => v.extend(ne_half(MIN32_WORD)),
        2 => {
            v.extend(ne_half(0));
            v.extend(ne_half(MIN32_WORD));
        }
        _ => {}
    }
    v
}

/// `unops::un_val`.
fn un_val(k: u32) -> Vec<Node> {
    let sx = || vec![local_get(1), un(UnOp::I32WrapI64), un(UnOp::I64ExtendI32S)];
    let mut v = match k {
        0 => {
            let mut v = sx();
            v.extend([i64c(1), bin64(IBin::Add)]);
            v
        }
        1 => {
            let mut v = sx();
            v.extend([i64c(1), bin64(IBin::Sub)]);
            v
        }
        2 => {
            let mut v = vec![i64c(0)];
            v.extend(sx());
            v.push(bin64(IBin::Sub));
            v
        }
        _ => {
            let mut v = sx();
            v.extend([i64c(0xFFFF_FFFF_FFFF_FFFF), bin64(IBin::Xor)]);
            v
        }
    };
    v.extend([
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        i64c(TAG_BITS),
        bin64(IBin::Or),
    ]);
    v
}

/// `ushr::ushr_ex`.
fn ushr_ex() -> Vec<Node> {
    vec![
        local_get(1),
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        local_get(2),
        i64c(31),
        bin64(IBin::And),
        bin64(IBin::ShrU),
        i64c(0x8000_0000),
        cmp64(ICmp::LtU),
        bin32(IBin::And),
    ]
}

/// `ushr::ushr_val`.
fn ushr_val() -> Vec<Node> {
    vec![
        local_get(1),
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        local_get(2),
        i64c(31),
        bin64(IBin::And),
        bin64(IBin::ShrU),
        i64c(0xFFFF_FFFF),
        bin64(IBin::And),
        i64c(TAG_BITS),
        bin64(IBin::Or),
    ]
}

/// `truth::tr_guard`.
fn tr_guard() -> Vec<Node> {
    let mut v = tag_test(1);
    v.extend([
        local_get(1),
        i64c(1),
        bin64(IBin::Or),
        i64c(TRUE),
        cmp64(ICmp::Eq),
        bin32(IBin::Or),
    ]);
    v
}

/// `truth::tflag`.
fn tflag() -> Vec<Node> {
    let mut v = tag_test(1);
    v.extend([
        local_get(1),
        un(UnOp::I32WrapI64),
        un(UnOp::I32Eqz),
        un(UnOp::I32Eqz),
        bin32(IBin::And),
        local_get(1),
        i64c(TRUE),
        cmp64(ICmp::Eq),
        bin32(IBin::Or),
    ]);
    v
}

/// `truth::not_val`.
fn not_val() -> Vec<Node> {
    let mut v = tflag();
    v.extend([
        un(UnOp::I32Eqz),
        un(UnOp::I64ExtendI32U),
        i64c(FALSE),
        bin64(IBin::Add),
    ]);
    v
}

/// `truth::lower_jump`.
fn lower_jump(jf: bool, cond: u32, lbl: usize, h: u32, pc: u32) -> Option<Node> {
    let mut rest = tflag();
    if jf {
        rest.push(un(UnOp::I32Eqz));
    }
    rest.push(Node::BrIf(lbl));
    Some(guarded(un_pre(cond, tr_guard())?, h, pc, chain(rest)))
}

// ----------------------------------------------------------------------------
// Handler indexes (`spec::handler_index`) of the lowered ops' handlers.
// ----------------------------------------------------------------------------

const H_ADD: u32 = 0;
const H_SUB: u32 = 1;
const H_MUL: u32 = 2;
const H_DIV: u32 = 3;
const H_NEG: u32 = 6;
const H_INC: u32 = 7;
const H_DEC: u32 = 8;
const H_BITAND: u32 = 9;
const H_BITOR: u32 = 10;
const H_BITXOR: u32 = 11;
const H_SHL: u32 = 12;
const H_SHR: u32 = 13;
const H_USHR: u32 = 14;
const H_BITNOT: u32 = 15;
const H_LT: u32 = 16;
const H_LE: u32 = 17;
const H_GT: u32 = 18;
const H_GE: u32 = 19;
const H_STRICTEQ: u32 = 20;
const H_NOT: u32 = 22;
const H_TOBOOLEAN: u32 = 25;
const H_GETPROP: u32 = 28;
const H_SETPROP: u32 = 29;
const H_CALL: u32 = 32;

// ----------------------------------------------------------------------------
// `fnspec`: one op, starts, the body.
// ----------------------------------------------------------------------------

/// The target of a jump op (`spec::jump_target`), `None` for any other.
#[must_use]
pub fn jump_target(i: &Instr) -> Option<u32> {
    match *i {
        Instr::Jump { target }
        | Instr::JumpIfUndefined { target, .. }
        | Instr::JumpIfNotUndefined { target, .. }
        | Instr::JumpIfNullish { target, .. }
        | Instr::JumpIfNotNullish { target, .. }
        | Instr::JumpIfTrue { target, .. }
        | Instr::JumpIfFalse { target, .. }
        | Instr::Loop { target } => Some(target),
        _ => None,
    }
}

/// `fnspec::straight`.
#[must_use]
pub fn straight(i: &Instr) -> bool {
    matches!(
        i,
        Instr::Nop
            | Instr::Move { .. }
            | Instr::LoadConst { .. }
            | Instr::LoadInt { .. }
            | Instr::LoadUndefined { .. }
            | Instr::LoadNull { .. }
            | Instr::LoadBool { .. }
            | Instr::LoadHole { .. }
            | Instr::GetThis { .. }
            | Instr::GetCallee { .. }
    )
}

// ----------------------------------------------------------------------------
// `calllower`: calls through the call cache.
// ----------------------------------------------------------------------------

/// `calllower::cc_ld`.
fn cc_ld(off: u64) -> Vec<Node> {
    vec![
        i64c(off),
        Node::Mem(MemOp::BoundsCheck {
            region: 4,
            size: 8,
            code: BOUNDS_CODE,
        }),
        Node::Mem(MemOp::Load {
            region: 4,
            ty: MTy::I64,
        }),
    ]
}

/// `callspec::site_off`.
fn site_off(k: u32) -> Option<u64> {
    u64::from(k).checked_mul(32)?.checked_add(16)
}

/// `calllower::call_flag`.
fn call_flag(k: u32, callee: u32, argc: u32) -> Option<Vec<Node>> {
    let e = site_off(k)?;
    let (e2, e3) = (e.checked_add(16)?, e.checked_add(24)?);
    let mut v = cc_ld(0);
    v.extend([i64c(0), cmp64(ICmp::Ne)]);
    v.extend(load_ins(reg_off(callee)?));
    v.extend(cc_ld(e));
    v.extend([cmp64(ICmp::Eq), bin32(IBin::And)]);
    v.extend(cc_ld(e));
    v.extend([i64c(0), cmp64(ICmp::Ne), bin32(IBin::And)]);
    v.push(i64c(u64::from(argc)));
    v.extend(cc_ld(e2));
    v.extend([cmp64(ICmp::LeU), bin32(IBin::And)]);
    v.extend(cc_ld(e2));
    v.extend([i64c(MAX_FILL), cmp64(ICmp::LeU), bin32(IBin::And)]);
    v.extend(cc_ld(e3));
    v.extend([i64c(MAX_FILL), cmp64(ICmp::LeU), bin32(IBin::And)]);
    v.extend(cc_ld(e2));
    v.extend(cc_ld(e3));
    v.extend([
        bin64(IBin::Add),
        local_tee(1),
        i64c(MAX_FILL),
        cmp64(ICmp::LeU),
        bin32(IBin::And),
    ]);
    v.extend(cc_ld(8));
    v.extend([i64c(RET_LIMIT), cmp64(ICmp::LtU), bin32(IBin::And)]);
    Some(v)
}

/// `calllower::fit_ins`.
fn fit_ins(cs: u64) -> Option<Vec<Node>> {
    Some(vec![
        local_get(0),
        i64c(cs.checked_add(HDR_SLOTS)?.checked_mul(8)?.checked_sub(8)?),
        bin64(IBin::Add),
        local_get(1),
        i64c(8),
        bin64(IBin::Mul),
        bin64(IBin::Add),
        Node::Mem(MemOp::BoundsCheck {
            region: 0,
            size: 8,
            code: H_CALL,
        }),
        op(Op::Drop),
    ])
}

/// `calllower::new_off`.
fn new_off(cs: u64, j: u64) -> Option<u64> {
    cs.checked_add(j)?.checked_mul(8)
}

/// `calllower::header_ins`.
fn header_ins(cs: u64, callee: u32, this: u32, argc: u32, pc: u32) -> Option<Vec<Node>> {
    let argc_word = enc_int32(i32::try_from(argc).ok()?);
    let mut v = store_ins(new_off(cs, HDR_CALLEE)?, load_ins(reg_off(callee)?));
    v.extend(store_ins(new_off(cs, HDR_THIS)?, load_ins(reg_off(this)?)));
    v.extend(store_ins(new_off(cs, HDR_ARGC)?, vec![i64c(argc_word)]));
    let mut ret = cc_ld(8);
    ret.extend([
        i64c(24),
        bin64(IBin::Shl),
        i64c(RAW_TAG | u64::from(pc)),
        bin64(IBin::Or),
    ]);
    v.extend(store_ins(new_off(cs, HDR_RET)?, ret));
    Some(v)
}

/// `calllower::args_ins`.
fn args_ins(cs: u64, args: u32, argc: u32) -> Option<Vec<Node>> {
    let mut v = Vec::new();
    for j in 0..argc {
        v.extend(store_ins(
            new_off(cs, HDR_SLOTS.checked_add(u64::from(j))?)?,
            load_ins(reg_off(args.checked_add(j)?)?),
        ));
    }
    Some(v)
}

/// `calllower::fill_one`.
fn fill_one(cs: u64, j: u64) -> Option<Node> {
    Some(then(
        chain(vec![i64c(j), local_get(1), cmp64(ICmp::LtU)]),
        if_(
            chain(store_ins(
                new_off(cs, HDR_SLOTS.checked_add(j)?)?,
                vec![i64c(UNDEFINED)],
            )),
            op(Op::Nop),
        ),
    ))
}

/// `calllower::push_ins`.
fn push_ins(cs: u64, callee: u32, this: u32, args: u32, argc: u32, pc: u32) -> Option<Vec<Node>> {
    let mut v = header_ins(cs, callee, this, argc, pc)?;
    v.extend(args_ins(cs, args, argc)?);
    for j in u64::from(argc)..MAX_FILL {
        v.push(fill_one(cs, j)?);
    }
    v.extend([
        local_get(0),
        i64c(cs.checked_mul(8)?),
        bin64(IBin::Add),
        local_set(0),
        Node::Exit(CALL_CODE, 0),
    ]);
    Some(v)
}

/// `calllower::lower_call`: `cs` is the running function's frame size,
/// `site` the call site of the `Call` at `pc`.
fn lower_call(
    cs: u64,
    site: u32,
    callee: u32,
    this: u32,
    args: u32,
    argc: u32,
    pc: u32,
) -> Option<Node> {
    if u64::from(pc) >= RET_LIMIT || u64::from(argc) > MAX_FILL {
        return Some(chain(exit_ins(H_CALL, pc)));
    }
    let mut rest = fit_ins(cs)?;
    rest.extend(push_ins(cs, callee, this, args, argc, pc)?);
    Some(guarded(
        call_flag(site, callee, argc)?,
        H_CALL,
        pc,
        chain(rest),
    ))
}

/// The lowering of the op at `pc` (`lower::lower`), with `lbl` the label of
/// its jump's target; `None` if the op is not lowered inline (a stop),
/// including a `LoadConst` whose constant `konst` gives no value for.
/// `cs` is the function's frame size and `site` the call site at `pc` (for
/// a `Call`).
fn lower(
    i: &Instr,
    pc: u32,
    lbl: usize,
    cs: u64,
    site: u32,
    konst: &dyn Fn(u32) -> Option<u64>,
) -> Option<Node> {
    let set = |dst, v| set_const(dst, v).map(chain);
    match *i {
        Instr::Nop => Some(op(Op::Nop)),
        Instr::Move { dst, src } => Some(chain(store_ins(reg_off(dst)?, load_ins(reg_off(src)?)))),
        Instr::LoadConst { dst, k } => set(dst, konst(k)?),
        Instr::LoadInt { dst, imm } => set(dst, enc_int32(imm)),
        Instr::LoadUndefined { dst } => set(dst, UNDEFINED),
        Instr::LoadNull { dst } => set(dst, NULL),
        Instr::LoadBool { dst, flag } => set(dst, if flag { TRUE } else { FALSE }),
        Instr::LoadHole { dst } => set(dst, HOLE),
        Instr::GetThis { dst } => {
            Some(chain(store_ins(reg_off(dst)?, load_ins(hdr_off(HDR_THIS)))))
        }
        Instr::GetCallee { dst } => Some(chain(store_ins(
            reg_off(dst)?,
            load_ins(hdr_off(HDR_CALLEE)),
        ))),
        Instr::Jump { .. } => Some(Node::Br(lbl)),
        Instr::JumpIfUndefined { src, .. } => jump_if_is(src, UNDEFINED, true, lbl).map(chain),
        Instr::JumpIfNotUndefined { src, .. } => jump_if_is(src, UNDEFINED, false, lbl).map(chain),
        Instr::JumpIfNullish { src, .. } => {
            let mut v = load_ins(reg_off(src)?);
            v.extend(nullish_rest(false, lbl));
            Some(chain(v))
        }
        Instr::JumpIfNotNullish { src, .. } => {
            let mut v = load_ins(reg_off(src)?);
            v.extend(nullish_rest(true, lbl));
            Some(chain(v))
        }
        Instr::Add { dst, a, b } => {
            lower_dbl(FBin::Add, dst, a, b, lower_arith(0, dst, a, b, H_ADD, pc)?)
        }
        Instr::Sub { dst, a, b } => {
            lower_dbl(FBin::Sub, dst, a, b, lower_arith(1, dst, a, b, H_SUB, pc)?)
        }
        Instr::Mul { dst, a, b } => {
            lower_dbl(FBin::Mul, dst, a, b, lower_arith(2, dst, a, b, H_MUL, pc)?)
        }
        Instr::Div { dst, a, b } => lower_dbl(FBin::Div, dst, a, b, chain(exit_ins(H_DIV, pc))),
        Instr::Lt { dst, a, b } => lower_bin(cmp_val(0), dst, a, b, H_LT, pc),
        Instr::Le { dst, a, b } => lower_bin(cmp_val(1), dst, a, b, H_LE, pc),
        Instr::Gt { dst, a, b } => lower_bin(cmp_val(2), dst, a, b, H_GT, pc),
        Instr::Ge { dst, a, b } => lower_bin(cmp_val(3), dst, a, b, H_GE, pc),
        Instr::StrictEq { dst, a, b } => lower_bin(cmp_val(4), dst, a, b, H_STRICTEQ, pc),
        Instr::StrictNe { dst, a, b } => lower_bin(cmp_val(5), dst, a, b, H_STRICTEQ, pc),
        Instr::BitAnd { dst, a, b } => lower_bin(bit_val(0), dst, a, b, H_BITAND, pc),
        Instr::BitOr { dst, a, b } => lower_bin(bit_val(1), dst, a, b, H_BITOR, pc),
        Instr::BitXor { dst, a, b } => lower_bin(bit_val(2), dst, a, b, H_BITXOR, pc),
        Instr::Shl { dst, a, b } => lower_bin(bit_val(3), dst, a, b, H_SHL, pc),
        Instr::Shr { dst, a, b } => lower_bin(bit_val(4), dst, a, b, H_SHR, pc),
        Instr::Inc { dst, src } => lower_un(un_flag(0), un_val(0), dst, src, H_INC, pc),
        Instr::Dec { dst, src } => lower_un(un_flag(1), un_val(1), dst, src, H_DEC, pc),
        Instr::Neg { dst, src } => lower_un(un_flag(2), un_val(2), dst, src, H_NEG, pc),
        Instr::BitNot { dst, src } => lower_un(un_flag(3), un_val(3), dst, src, H_BITNOT, pc),
        Instr::UShr { dst, a, b } => lower_bin2(ushr_ex(), ushr_val(), dst, a, b, H_USHR, pc),
        Instr::Not { dst, src } => lower_un(tr_guard(), not_val(), dst, src, H_NOT, pc),
        Instr::JumpIfTrue { cond, .. } => lower_jump(false, cond, lbl, H_TOBOOLEAN, pc),
        Instr::JumpIfFalse { cond, .. } => lower_jump(true, cond, lbl, H_TOBOOLEAN, pc),
        Instr::GetProp { dst, obj, ic, .. } => lower_get_prop(dst, obj, ic, pc),
        Instr::SetProp { obj, val, ic, .. } => lower_set_prop(obj, val, ic, pc),
        Instr::Call {
            callee,
            this,
            args,
            argc,
            ..
        } => lower_call(cs, site, callee, this, args, argc, pc),
        _ => None,
    }
}

// ----------------------------------------------------------------------------
// `proplower`: property access through the inline cache.
// ----------------------------------------------------------------------------

/// `proplower::index_mask`.
const INDEX_MASK: u64 = 0xFFFF_FFFF;

/// `proplower::tbl_ld`.
fn tbl_ld(k: u64) -> Vec<Node> {
    vec![
        local_get(2),
        i64c(k.saturating_mul(8)),
        bin64(IBin::Add),
        Node::Mem(MemOp::BoundsCheck {
            region: 1,
            size: 8,
            code: BOUNDS_CODE,
        }),
        Node::Mem(MemOp::Load {
            region: 1,
            ty: MTy::I64,
        }),
    ]
}

/// `proplower::ic_ld`.
fn ic_ld(off: u64) -> Vec<Node> {
    vec![
        i64c(off),
        Node::Mem(MemOp::BoundsCheck {
            region: 3,
            size: 8,
            code: BOUNDS_CODE,
        }),
        Node::Mem(MemOp::Load {
            region: 3,
            ty: MTy::I64,
        }),
    ]
}

/// The byte offset of site `ic`'s entry in the cache table.
fn ic_off(ic: u32) -> u64 {
    u64::from(ic).saturating_mul(16)
}

/// `proplower::find_ins`.
fn find_ins(obj: u32, h: u32) -> Option<Vec<Node>> {
    let mut v = load_ins(reg_off(obj)?);
    v.extend([
        local_tee(1),
        i64c(INDEX_MASK),
        bin64(IBin::And),
        i64c(32),
        bin64(IBin::Mul),
        local_tee(2),
        i64c(24),
        bin64(IBin::Add),
        Node::Mem(MemOp::BoundsCheck {
            region: 1,
            size: 8,
            code: h,
        }),
        op(Op::Drop),
    ]);
    Some(v)
}

/// `proplower::hit_ins`, with `ref_test`, `nonempty_test`, `shape_test`,
/// `slot_test` and, for a set, `plain_test` in turn.
fn hit_ins(ic: u32, set: bool) -> Vec<Node> {
    let at = ic_off(ic);
    let mut v = tbl_ld(0);
    v.extend([local_get(1), cmp64(ICmp::Eq)]);
    v.extend(ic_ld(at));
    v.extend([i64c(0), cmp64(ICmp::Ne), bin32(IBin::And)]);
    v.extend(tbl_ld(1));
    v.extend([i64c(INDEX_MASK), bin64(IBin::And)]);
    v.extend(ic_ld(at));
    v.extend([cmp64(ICmp::Eq), bin32(IBin::And)]);
    v.extend(ic_ld(at.saturating_add(8)));
    v.extend(tbl_ld(3));
    v.extend([cmp64(ICmp::LtU), bin32(IBin::And)]);
    if set {
        v.extend(tbl_ld(1));
        v.extend([
            i64c(32),
            bin64(IBin::ShrU),
            un(UnOp::I64Eqz),
            bin32(IBin::And),
        ]);
    }
    v
}

/// `proplower::slot_addr_ins`.
fn slot_addr_ins(ic: u32) -> Vec<Node> {
    let mut v = tbl_ld(2);
    v.extend(ic_ld(ic_off(ic).saturating_add(8)));
    v.extend([
        i64c(8),
        bin64(IBin::Mul),
        bin64(IBin::Add),
        Node::Mem(MemOp::BoundsCheck {
            region: 2,
            size: 8,
            code: BOUNDS_CODE,
        }),
    ]);
    v
}

/// `proplower::lower_get_prop`.
fn lower_get_prop(dst: u32, obj: u32, ic: u32, pc: u32) -> Option<Node> {
    let mut p = find_ins(obj, H_GETPROP)?;
    p.extend(hit_ins(ic, false));
    let mut val = slot_addr_ins(ic);
    val.push(Node::Mem(MemOp::Load {
        region: 2,
        ty: MTy::I64,
    }));
    Some(guarded(
        p,
        H_GETPROP,
        pc,
        chain(store_ins(reg_off(dst)?, val)),
    ))
}

/// `proplower::lower_set_prop`.
fn lower_set_prop(obj: u32, val: u32, ic: u32, pc: u32) -> Option<Node> {
    let mut p = find_ins(obj, H_SETPROP)?;
    p.extend(hit_ins(ic, true));
    let mut rest = slot_addr_ins(ic);
    rest.extend(load_ins(reg_off(val)?));
    rest.push(Node::Mem(MemOp::Store {
        region: 2,
        ty: MTy::I64,
    }));
    Some(guarded(p, H_SETPROP, pc, chain(rest)))
}

// ----------------------------------------------------------------------------
// `lower`: the double fast path (the front end's modelling choice 9).
// ----------------------------------------------------------------------------

/// `lower::dbl_test`.
fn dbl_test(x: usize) -> Vec<Node> {
    vec![
        local_get(x),
        i64c(48),
        bin64(IBin::ShrU),
        i64c(0xFFF9),
        cmp64(ICmp::LtU),
        local_get(x),
        i64c(0x7FFF_FFFF_FFFF_FFFF),
        bin64(IBin::And),
        i64c(0x7FF0_0000_0000_0000),
        cmp64(ICmp::LeU),
        local_get(x),
        i64c(CANON_NAN),
        cmp64(ICmp::Eq),
        bin32(IBin::Or),
        bin32(IBin::And),
    ]
}

/// `lower::dbl_val`.
fn dbl_val(f: FBin) -> Vec<Node> {
    vec![
        local_get(1),
        un(UnOp::F64ReinterpretI64),
        local_get(2),
        un(UnOp::F64ReinterpretI64),
        op(Op::Bin(BinOp::F64(f))),
        un(UnOp::I64ReinterpretF64),
        local_set(3),
        i64c(CANON_NAN),
        local_get(3),
        local_get(3),
        i64c(0x7FFF_FFFF_FFFF_FFFF),
        bin64(IBin::And),
        i64c(0x7FF0_0000_0000_0000),
        cmp64(ICmp::GtU),
        op(Op::Select),
    ]
}

/// `lower::dbl_try`.
fn dbl_try(f: FBin, dst: u32, a: u32, b: u32) -> Option<Node> {
    let mut arm = cvt_sel(1);
    arm.extend(cvt_sel(2));
    arm.extend(store_ins(reg_off(dst)?, dbl_val(f)));
    arm.push(Node::Br(1));
    let mut v = operands_ins(a, b)?;
    v.extend(num_test());
    v.push(if_(chain(arm), op(Op::Nop)));
    Some(chain(v))
}

/// `lower::num_test`.
fn num_test() -> Vec<Node> {
    let mut v = dbl_test(1);
    v.extend(tag_test(1));
    v.push(bin32(IBin::Or));
    v.extend(dbl_test(2));
    v.extend(tag_test(2));
    v.push(bin32(IBin::Or));
    v.push(bin32(IBin::And));
    v.extend(tag_test(1));
    v.extend(tag_test(2));
    v.push(bin32(IBin::And));
    v.push(un(UnOp::I32Eqz));
    v.push(bin32(IBin::And));
    v
}

/// `lower::cvt_sel`.
fn cvt_sel(x: usize) -> Vec<Node> {
    let mut v = vec![
        local_get(x),
        un(UnOp::I32WrapI64),
        un(UnOp::F64ConvertI32S),
        un(UnOp::I64ReinterpretF64),
        local_get(x),
    ];
    v.extend(tag_test(x));
    v.push(op(Op::Select));
    v.push(local_set(x));
    v
}

/// `lower::lower_dbl`.
fn lower_dbl(f: FBin, dst: u32, a: u32, b: u32, rest: Node) -> Option<Node> {
    Some(Node::Block(Box::new(then(dbl_try(f, dst, a, b)?, rest))))
}

/// `fnspec::set_local`.
fn set_local(x: usize, v: u64) -> Node {
    then(i64c(v), local_set(x))
}

/// `fnspec::stop_ins`.
fn stop_ins(pc: u32) -> Node {
    then(set_local(PC_LOCAL, u64::from(pc)), Node::Exit(STOP_CODE, 0))
}

/// `fnspec::is_back_edge`: a `Loop` whose target is not after it.
fn is_back_edge(i: &Instr, pc: u32) -> bool {
    matches!(*i, Instr::Loop { target } if target <= pc)
}

/// `fnspec::back_edge`, with `resume` the target's resume index and `lbl`
/// the body loop's label (`fnspec::loop_label`).
fn back_edge(pc: u32, resume: u32, lbl: usize) -> Node {
    chain(vec![
        set_local(PC_LOCAL, u64::from(pc)),
        local_get(FUEL_LOCAL),
        un(UnOp::I64Eqz),
        if_(Node::Exit(STOP_CODE, 0), op(Op::Nop)),
        local_get(FUEL_LOCAL),
        i64c(1),
        bin64(IBin::Sub),
        local_set(FUEL_LOCAL),
        set_local(RESUME_LOCAL, u64::from(resume)),
        Node::Br(lbl),
    ])
}

/// A function compiled to the layout of [`super::fnspec`].
pub struct Compiled {
    /// The body (`fnspec::fn_body`).
    pub body: Node,
    /// For each `pc` (the end included), its resume index if it is a start
    /// (`fnspec::resume_index`).
    pub starts: Vec<Option<u32>>,
    /// For each `pc`, whether entering there runs at least one op before an
    /// exit: a start whose op is compiled inline. The host enters only there.
    pub worth_entering: Vec<bool>,
    /// The number of call sites (`callspec::n_sites`): the `Call` ops.
    pub call_sites: u32,
}

impl std::fmt::Debug for Compiled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Compiled")
            .field("starts", &self.starts.len())
            .finish_non_exhaustive()
    }
}

/// Compile the function whose ops are `ops` (`fnspec::fn_body`). `konst(k)`
/// is the value `LoadConst` of constant `k` stores (its bits), if any.
/// `frame` is the function's frame size in slots (`spec::frame_size`).
/// `None` if the function is too large ([`MAX_OPS`], [`MAX_STARTS`]) or a
/// register is out of reach.
#[must_use]
pub fn compile(ops: &[Instr], frame: u64, konst: &dyn Fn(u32) -> Option<u64>) -> Option<Compiled> {
    let n = ops.len();
    if n > MAX_OPS {
        return None;
    }
    u32::try_from(n).ok()?;
    let cs = frame;
    // `callspec::call_site`, at each `pc`.
    let mut sites = Vec::with_capacity(n.checked_add(1)?);
    let mut nsites: u32 = 0;
    for i in ops {
        sites.push(nsites);
        if matches!(i, Instr::Call { .. }) {
            nsites = nsites.checked_add(1)?;
        }
    }
    sites.push(nsites);
    let site_of = |p: usize| sites.get(p).copied();
    // `fnspec::straight`, except that a `LoadConst` with no value is a stop.
    let falls = |i: &Instr| match *i {
        Instr::LoadConst { k, .. } => konst(k).is_some(),
        _ => straight(i),
    };
    // `fnspec::is_start`.
    let mut start = vec![false; n.checked_add(1)?];
    for (p, s) in start.iter_mut().enumerate() {
        *s = p == 0
            || p == n
            || p.checked_sub(1)
                .and_then(|q| ops.get(q))
                .is_some_and(|i| !falls(i));
    }
    for i in ops {
        if let Some(t) = jump_target(i)
            && let Some(s) = usize::try_from(t).ok().and_then(|t| start.get_mut(t))
        {
            *s = true;
        }
    }
    // `fnspec::starts_below`, at each `pc` and one past the end.
    let mut below = Vec::with_capacity(n.checked_add(2)?);
    let mut count: u32 = 0;
    below.push(0u32);
    for &s in &start {
        if s {
            count = count.checked_add(1)?;
        }
        below.push(count);
    }
    if usize::try_from(count).ok()? > MAX_STARTS {
        return None;
    }
    let starts: Vec<Option<u32>> = start
        .iter()
        .zip(&below)
        .map(|(&s, &b)| s.then_some(b))
        .collect();

    // `fnspec::op_code`, with `fnspec::fwd_label`.
    let op_code = |p: usize| -> Option<Node> {
        let i = ops.get(p)?;
        let pc = u32::try_from(p).ok()?;
        let target = jump_target(i);
        let forward = target.is_none_or(|t| t > pc);
        let lbl = match target {
            Some(t) if forward => {
                let bt = *below.get(usize::try_from(t).ok()?)?;
                let bp = *below.get(p.checked_add(1)?)?;
                usize::try_from(bt.checked_sub(bp)?).ok()?
            }
            _ => 0,
        };
        if is_back_edge(i, pc) {
            let t = usize::try_from(target?).ok()?;
            let resume = *below.get(t)?;
            let lbl = usize::try_from(count.checked_sub(*below.get(p.checked_add(1)?)?)?).ok()?;
            return Some(back_edge(pc, resume, lbl));
        }
        let lowered = if forward && !matches!(i, Instr::Loop { .. }) {
            lower(i, pc, lbl, cs, site_of(p)?, konst)
        } else {
            None
        };
        Some(match lowered {
            None => stop_ins(pc),
            Some(l) if straight(i) => l,
            Some(l) => then(set_local(PC_LOCAL, u64::from(pc)), l),
        })
    };
    let worth_entering: Vec<bool> = (0..=n)
        .map(|p| {
            start.get(p).copied().unwrap_or(false)
                && ops.get(p).is_some_and(|i| {
                    let pc = u32::try_from(p).unwrap_or(u32::MAX);
                    is_back_edge(i, pc)
                        || (jump_target(i).is_none_or(|t| t > pc)
                            && !matches!(i, Instr::Loop { .. })
                            && site_of(p).is_some_and(|k| lower(i, pc, 0, cs, k, konst).is_some()))
                })
        })
        .collect();

    // `fnspec::seg_code`, built from its end.
    let seg_code = |p: usize| -> Option<Node> {
        if p >= n {
            return Some(stop_ins(u32::try_from(p).ok()?));
        }
        let mut end = p.checked_add(1)?;
        while end < n && !start.get(end).copied().unwrap_or(true) {
            end = end.checked_add(1)?;
        }
        let mut codes = Vec::new();
        for q in p..end {
            codes.push(op_code(q)?);
        }
        Some(chain(codes))
    };

    // `fnspec::dispatch` and `fnspec::block_of`, from start 0 outwards.
    let labels: Vec<usize> = (1..=usize::try_from(count).ok()?).collect();
    let dispatch = then(
        local_get(RESUME_LOCAL),
        then(un(UnOp::I32WrapI64), Node::BrTable(labels, 0)),
    );
    let mut block = Node::Block(Box::new(then(
        Node::Block(Box::new(dispatch)),
        Node::Exit(BAD_RESUME_CODE, 0),
    )));
    let mut prev = 0usize;
    for p in 1..=n {
        if start.get(p).copied().unwrap_or(false) {
            block = Node::Block(Box::new(then(block, seg_code(prev)?)));
            prev = p;
        }
    }
    let body = Node::Loop(Box::new(then(block, seg_code(n)?)));
    Some(Compiled {
        body,
        starts,
        worth_entering,
        call_sites: nsites,
    })
}
