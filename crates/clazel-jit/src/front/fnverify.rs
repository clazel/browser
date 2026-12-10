//! The **verified whole-function compiler** (jit.md J.10): the ops of one
//! function ([`super::fncontract::XOp`]) → one [`Node`], proven to be the
//! layout [`super::fnspec::fn_body`] of the code they stand for
//! ([`super::fncontract::compiled`]).
//!
//! Every builder here is the spec function of the same name in
//! [`super::lower`] (or [`super::blocks`], [`super::proplower`], ...),
//! written as executable code, and its `ensures` says that the instructions
//! it returns are that function's, with exit types erased
//! ([`super::fnspec::erase`], modelling choice 12): [`nv`] of the result is
//! [`es`] of the spec's list, or the result's view is [`erase`] of the
//! spec's instruction.
//!
//! [`erase`]: super::fnspec::erase

#[allow(unused_imports)]
use super::spec::*;
use crate::cfspec::{MTy, MemOp, Node};
use crate::spec::Op;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

// ============================================================================
// Section: lists of nodes
// ============================================================================

/// The LIR instructions a list of nodes stands for.
pub open spec fn nv(v: Seq<Node>) -> Seq<lir::Instr> {
    v.map_values(|n: Node| n@)
}

/// A list of LIR instructions with exit types erased.
pub open spec fn es(v: Seq<lir::Instr>) -> Seq<lir::Instr> {
    v.map_values(|i: lir::Instr| super::fnspec::erase(i))
}

/// [`nv`] and [`es`] of an append.
pub broadcast proof fn lemma_nv_es_add(a: Seq<Node>, b: Seq<Node>, x: Seq<lir::Instr>, y: Seq<lir::Instr>)
    ensures
        #[trigger] nv(a + b) == nv(a) + nv(b),
        #[trigger] es(x + y) == es(x) + es(y),
{
    assert(nv(a + b) =~= nv(a) + nv(b));
    assert(es(x + y) =~= es(x) + es(y));
}

/// [`nv`] and [`es`] of a push.
pub broadcast proof fn lemma_nv_es_push(a: Seq<Node>, n: Node, x: Seq<lir::Instr>, i: lir::Instr)
    ensures
        #[trigger] nv(a.push(n)) == nv(a).push(n@),
        #[trigger] es(x.push(i)) == es(x).push(super::fnspec::erase(i)),
{
    assert(nv(a.push(n)) =~= nv(a).push(n@));
    assert(es(x.push(i)) =~= es(x).push(super::fnspec::erase(i)));
}

/// [`super::fnspec::erase`] goes inside [`super::run::chain`].
pub proof fn lemma_erase_chain(s: Seq<lir::Instr>)
    ensures
        super::fnspec::erase(super::run::chain(s)) == super::run::chain(es(s)),
    decreases s.len(),
{
    if s.len() == 0 {
    } else if s.len() == 1 {
    } else {
        lemma_erase_chain(s.skip(1));
        assert(es(s).skip(1) =~= es(s.skip(1)));
    }
}

/// `a`, then `b`.
pub fn cat(a: Vec<Node>, b: Vec<Node>) -> (r: Vec<Node>)
    ensures
        r@ == a@ + b@,
{
    let mut a = a;
    let mut b = b;
    a.append(&mut b);
    a
}

/// `v` and `n` after it.
pub fn snoc(v: Vec<Node>, n: Node) -> (r: Vec<Node>)
    ensures
        r@ == v@.push(n),
{
    let mut v = v;
    v.push(n);
    v
}

/// [`super::run::chain`]: right-nested `then`, `nop` for none.
pub fn chain(v: Vec<Node>) -> (r: Node)
    ensures
        r@ == super::run::chain(nv(v@)),
{
    let ghost o = nv(v@);
    let mut v = v;
    let mut acc = match v.pop() {
        None => {
            return Node::Op(Op::Nop);
        },
        Some(n) => n,
    };
    assert(o.subrange(v@.len() as int, o.len() as int) =~= seq![acc@]);
    while !v.is_empty()
        invariant
            o.len() >= 1,
            v@.len() < o.len(),
            nv(v@) =~= o.subrange(0, v@.len() as int),
            acc@ == super::run::chain(o.subrange(v@.len() as int, o.len() as int)),
        decreases v@.len(),
    {
        let ghost k = v@.len();
        let ghost vv = v@;
        let n = match v.pop() {
            None => {
                return acc;
            },
            Some(n) => n,
        };
        assert(vv[k - 1] == n);
        assert(nv(vv)[k - 1] == n@);
        assert(nv(v@) =~= o.subrange(0, v@.len() as int));
        let ghost sub = o.subrange(k - 1, o.len() as int);
        assert(sub.skip(1) =~= o.subrange(k as int, o.len() as int));
        assert(sub[0] == n@);
        acc = Node::Then(Box::new(n), Box::new(acc));
    }
    assert(o.subrange(0, o.len() as int) =~= o);
    acc
}

/// [`super::run::then`].
pub fn then(a: Node, b: Node) -> (r: Node)
    ensures
        r@ == super::run::then(a@, b@),
{
    Node::Then(Box::new(a), Box::new(b))
}

/// `if` with the empty block type.
pub fn if_(t: Node, e: Node) -> (r: Node)
    ensures
        r@ == lir::Instr::If(super::lower::bt0(), Box::new(t@), Box::new(e@)),
{
    Node::If(Box::new(t), Box::new(e))
}

// ============================================================================
// Section: one instruction
// ============================================================================

/// [`super::lower::i64c`].
pub fn i64c(n: u64) -> (r: Node)
    ensures
        r@ == super::lower::i64c(n),
{
    Node::Op(Op::Const(lir::Val::I64(n)))
}

/// `local.get x`.
pub fn local_get(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalGet(x as nat),
{
    Node::Op(Op::LocalGet(x))
}

/// `local.set x`.
pub fn local_set(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalSet(x as nat),
{
    Node::Op(Op::LocalSet(x))
}

/// `local.tee x`.
pub fn local_tee(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalTee(x as nat),
{
    Node::Op(Op::LocalTee(x))
}

/// An `i64` operation.
pub fn bin64(b: lir::IBin) -> (r: Node)
    ensures
        r@ == lir::Instr::Bin(lir::BinOp::I64(b)),
{
    Node::Op(Op::Bin(lir::BinOp::I64(b)))
}

/// An `i32` operation.
pub fn bin32(b: lir::IBin) -> (r: Node)
    ensures
        r@ == lir::Instr::Bin(lir::BinOp::I32(b)),
{
    Node::Op(Op::Bin(lir::BinOp::I32(b)))
}

/// [`super::lower::cmp64`].
pub fn cmp64(o: lir::ICmp) -> (r: Node)
    ensures
        r@ == super::lower::cmp64(o),
{
    Node::Op(Op::Bin(lir::BinOp::I64Cmp(o)))
}

/// A unary operation.
pub fn un(u: lir::UnOp) -> (r: Node)
    ensures
        r@ == lir::Instr::Un(u),
{
    Node::Op(Op::Un(u))
}

/// `nop`.
pub fn nop() -> (r: Node)
    ensures
        r@ == lir::Instr::Nop,
{
    Node::Op(Op::Nop)
}

/// A bounds check of 8 bytes of `region`, exiting with `code`.
pub fn bc(region: usize, code: u32) -> (r: Node)
    ensures
        r@ == (lir::Instr::BoundsCheck { region: region as nat, size: 8, code: code as nat }),
{
    Node::Mem(MemOp::BoundsCheck { region, size: 8, code })
}

/// An `i64` load from `region`.
pub fn ld(region: usize) -> (r: Node)
    ensures
        r@ == (lir::Instr::Load { region: region as nat, ty: lir::Ty::I64 }),
{
    Node::Mem(MemOp::Load { region, ty: MTy::I64 })
}

/// An `i64` store to `region`.
pub fn st(region: usize) -> (r: Node)
    ensures
        r@ == (lir::Instr::Store { region: region as nat, ty: lir::Ty::I64 }),
{
    Node::Mem(MemOp::Store { region, ty: MTy::I64 })
}

// ============================================================================
// Section: `lower`'s blocks
// ============================================================================

/// [`super::lower::addr_ins`].
pub fn addr_ins(off: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::addr_ins(off as nat)),
{
    let v = vec![
        local_get(0),
        i64c(off),
        bin64(lir::IBin::Add),
        bc(0, 1000),
    ];
    assert(nv(v@) =~= es(super::lower::addr_ins(off as nat)));
    v
}

/// [`super::lower::load_ins`].
pub fn load_ins(off: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::load_ins(off as nat)),
{
    broadcast use lemma_nv_es_push;

    let v = snoc(addr_ins(off), ld(0));
    assert(nv(v@) =~= es(super::lower::load_ins(off as nat)));
    v
}

/// [`super::lower::store_ins`].
pub fn store_ins(off: u64, val: Vec<Node>, Ghost(sv): Ghost<Seq<lir::Instr>>) -> (r: Vec<Node>)
    requires
        nv(val@) == es(sv),
    ensures
        nv(r@) == es(super::lower::store_ins(off as nat, sv)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let a = addr_ins(off);
    let v = snoc(cat(a, val), st(0));
    assert(nv(v@) =~= es(super::lower::store_ins(off as nat, sv)));
    v
}

/// [`super::spec::reg_off`] of a `u32` register, which fits.
pub fn roff(r: u32) -> (o: u64)
    ensures
        o as nat == reg_off(r as nat),
{
    let r64 = r as u64;
    match r64.checked_add(4) {
        Some(x) => match x.checked_mul(8) {
            Some(o) => o,
            None => {
                assert(false);
                0
            },
        },
        None => {
            assert(false);
            0
        },
    }
}

/// [`super::lower::exit_ins`], with `h` the handler's index.
pub fn exit_ins(h: u32, pc: u32, Ghost(hid): Ghost<js::HandlerId>) -> (r: Vec<Node>)
    requires
        h as nat == handler_index(hid),
    ensures
        nv(r@) == es(super::lower::exit_ins(hid, pc as nat)),
{
    let v = vec![
        Node::Op(Op::Const(lir::Val::I32(pc))),
        Node::Exit(h, 1),
    ];
    let ghost sp = super::lower::exit_ins(hid, pc as nat);
    assert(super::fnspec::erase(sp[1]) == v@[1]@) by {
        assert(Seq::new(1, |i: int| lir::Ty::I64) =~= Seq::new(
            seq![lir::Ty::I32].len(),
            |j: int| lir::Ty::I64,
        ));
    }
    assert(nv(v@) =~= es(sp));
    v
}

/// [`super::lower::set_const`].
pub fn set_const(dst: u32, c: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::set_const(dst as nat, c)),
{
    let val = vec![
        i64c(c),
    ];
    let ghost sv = seq![super::lower::i64c(c)];
    assert(nv(val@) =~= es(sv));
    store_ins(roff(dst), val, Ghost(sv))
}

/// [`super::lower::jump_if_is`].
pub fn jump_if_is(src: u32, c: u64, eq: bool, lbl: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::jump_if_is(src as nat, c, eq, lbl as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let t = vec![
        i64c(c),
        cmp64(if eq { lir::ICmp::Eq } else { lir::ICmp::Ne }),
        Node::BrIf(lbl),
    ];
    let ghost ts = seq![
        super::lower::i64c(c),
        super::lower::cmp64(if eq { lir::ICmp::Eq } else { lir::ICmp::Ne }),
        lir::Instr::BrIf(lbl as nat),
    ];
    assert(nv(t@) =~= es(ts));
    let v = cat(load_ins(roff(src)), t);
    assert(super::lower::jump_if_is(src as nat, c, eq, lbl as nat) == super::lower::load_ins(
        reg_off(src as nat),
    ) + ts);
    v
}

/// [`super::lower::nullish_rest`].
pub fn nullish_rest(not_nullish: bool, lbl: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::nullish_rest(not_nullish, lbl as nat)),
{
    let o1 = if not_nullish { lir::ICmp::Ne } else { lir::ICmp::Eq };
    let o2 = if not_nullish { lir::ICmp::Ne } else { lir::ICmp::Eq };
    let comb = if not_nullish { lir::IBin::And } else { lir::IBin::Or };
    let v = vec![
        local_tee(1),
        i64c(0xFFFA_0000_0000_0000),
        cmp64(o1),
        local_get(1),
        i64c(0xFFFA_0000_0000_0001),
        cmp64(o2),
        bin32(comb),
        Node::BrIf(lbl),
    ];
    assert(nv(v@) =~= es(super::lower::nullish_rest(not_nullish, lbl as nat)));
    v
}

/// [`super::lower::tag_test`].
pub fn tag_test(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::tag_test(x as nat)),
{
    let v = vec![
        local_get(x),
        i64c(32),
        bin64(lir::IBin::ShrU),
        i64c(0xFFF9_0000),
        cmp64(lir::ICmp::Eq),
    ];
    assert(nv(v@) =~= es(super::lower::tag_test(x as nat)));
    v
}

/// [`super::lower::operands_ins`].
pub fn operands_ins(a: u32, b: u32) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::operands_ins(a as nat, b as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = snoc(load_ins(roff(a)), local_set(1));
    let v = snoc(cat(v, load_ins(roff(b))), local_set(2));
    assert(nv(v@) =~= es(super::lower::operands_ins(a as nat, b as nat)));
    v
}

/// [`super::lower::guard1_ins`].
pub fn guard1_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::guard1_ins()),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = snoc(cat(tag_test(1), tag_test(2)), bin32(lir::IBin::And));
    assert(nv(v@) =~= es(super::lower::guard1_ins()));
    v
}

/// [`super::lower::sext_local`].
pub fn sext_local(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::sext_local(x as nat)),
{
    let v = vec![
        local_get(x),
        un(lir::UnOp::I32WrapI64),
        un(lir::UnOp::I64ExtendI32S),
    ];
    assert(nv(v@) =~= es(super::lower::sext_local(x as nat)));
    v
}

/// [`super::arith::ibin_of`].
pub fn ibin_of(k: u32) -> (r: lir::IBin)
    ensures
        r == super::arith::ibin_of(k as nat),
{
    if k == 0 {
        lir::IBin::Add
    } else if k == 1 {
        lir::IBin::Sub
    } else {
        lir::IBin::Mul
    }
}

/// [`super::lower::compute_ins`].
pub fn compute_ins(k: u32) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::compute_ins(k as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = cat(sext_local(1), sext_local(2));
    let v = snoc(snoc(v, bin64(ibin_of(k))), local_set(3));
    assert(nv(v@) =~= es(super::lower::compute_ins(k as nat)));
    v
}

/// [`super::lower::fits_ins`].
pub fn fits_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::fits_ins()),
{
    let v = vec![
        local_get(3),
        un(lir::UnOp::I32WrapI64),
        un(lir::UnOp::I64ExtendI32S),
        local_get(3),
        cmp64(lir::ICmp::Eq),
    ];
    assert(nv(v@) =~= es(super::lower::fits_ins()));
    v
}

/// [`super::lower::mul_tail_ins`].
pub fn mul_tail_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::mul_tail_ins()),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let a = vec![
        local_get(3),
        un(lir::UnOp::I64Eqz),
    ];
    let b = vec![
        bin64(lir::IBin::Or),
        i64c(0),
        cmp64(lir::ICmp::LtS),
        bin32(lir::IBin::And),
        un(lir::UnOp::I32Eqz),
        bin32(lir::IBin::And),
    ];
    let v = cat(cat(cat(a, sext_local(1)), sext_local(2)), b);
    assert(nv(v@) =~= es(super::lower::mul_tail_ins()));
    v
}

/// [`super::lower::guard2_ins`].
pub fn guard2_ins(k: u32) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::guard2_ins(k as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    if k == 2 {
        cat(fits_ins(), mul_tail_ins())
    } else {
        fits_ins()
    }
}

/// [`super::lower::tagged_ins`].
pub fn tagged_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::tagged_ins()),
{
    let v = vec![
        local_get(3),
        i64c(0xFFFF_FFFF),
        bin64(lir::IBin::And),
        i64c(0xFFF9_0000_0000_0000),
        bin64(lir::IBin::Or),
    ];
    assert(nv(v@) =~= es(super::lower::tagged_ins()));
    v
}

/// `chain` of a list, with the erasure moved out.
pub fn chain_e(v: Vec<Node>, Ghost(sv): Ghost<Seq<lir::Instr>>) -> (r: Node)
    requires
        nv(v@) == es(sv),
    ensures
        r@ == super::fnspec::erase(super::run::chain(sv)),
{
    proof {
        lemma_erase_chain(sv);
    }
    chain(v)
}

/// [`super::lower::lower_arith`].
pub fn lower_arith(k: u32, dst: u32, a: u32, b: u32, h: u32, pc: u32, Ghost(hid): Ghost<js::HandlerId>) -> (r: Node)
    requires
        h as nat == handler_index(hid),
    ensures
        r@ == super::fnspec::erase(
            super::lower::lower_arith(k as nat, dst as nat, a as nat, b as nat, hid, pc as nat),
        ),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let ghost exs = super::lower::exit_ins(hid, pc as nat);
    let ghost sts = super::lower::store_ins(reg_off(dst as nat), super::lower::tagged_ins());
    let store = chain_e(
        store_ins(roff(dst), tagged_ins(), Ghost(super::lower::tagged_ins())),
        Ghost(sts),
    );
    let exit1 = chain_e(exit_ins(h, pc, Ghost(hid)), Ghost(exs));
    let exit2 = chain_e(exit_ins(h, pc, Ghost(hid)), Ghost(exs));
    let ghost ex = super::run::chain(exs);
    let ghost stc = super::run::chain(sts);
    let ghost ins = (super::lower::compute_ins(k as nat) + super::lower::guard2_ins(k as nat)).push(
        lir::Instr::If(super::lower::bt0(), Box::new(stc), Box::new(ex)),
    );
    let inner = cat(compute_ins(k), guard2_ins(k));
    let i1 = if_(store, exit1);
    let inner = snoc(inner, i1);
    assert(nv(inner@) =~= es(ins));
    let inner = chain_e(inner, Ghost(ins));
    let ghost outs = (super::lower::operands_ins(a as nat, b as nat)
        + super::lower::guard1_ins()).push(
        lir::Instr::If(super::lower::bt0(), Box::new(super::run::chain(ins)), Box::new(ex)),
    );
    let o1 = if_(inner, exit2);
    let outer = snoc(cat(operands_ins(a, b), guard1_ins()), o1);
    assert(nv(outer@) =~= es(outs));
    chain_e(outer, Ghost(outs))
}

// ============================================================================
// Section: the double fast path
// ============================================================================

/// [`super::lower::dbl_test`].
pub fn dbl_test(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::dbl_test(x as nat)),
{
    let v = vec![
        local_get(x),
        i64c(48),
        bin64(lir::IBin::ShrU),
        i64c(0xFFF9),
        cmp64(lir::ICmp::LtU),
        local_get(x),
        i64c(0x7FFF_FFFF_FFFF_FFFF),
        bin64(lir::IBin::And),
        i64c(0x7FF0_0000_0000_0000),
        cmp64(lir::ICmp::LeU),
        local_get(x),
        i64c(js::CANON_NAN),
        cmp64(lir::ICmp::Eq),
        bin32(lir::IBin::Or),
        bin32(lir::IBin::And),
    ];
    assert(nv(v@) =~= es(super::lower::dbl_test(x as nat)));
    v
}

/// [`super::lower::dbl_val`].
pub fn dbl_val(f: lir::FBin) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::dbl_val(f)),
{
    let v = vec![
        local_get(1),
        un(lir::UnOp::F64ReinterpretI64),
        local_get(2),
        un(lir::UnOp::F64ReinterpretI64),
        Node::Op(Op::Bin(lir::BinOp::F64(f))),
        un(lir::UnOp::I64ReinterpretF64),
        local_set(3),
        i64c(js::CANON_NAN),
        local_get(3),
        local_get(3),
        i64c(0x7FFF_FFFF_FFFF_FFFF),
        bin64(lir::IBin::And),
        i64c(0x7FF0_0000_0000_0000),
        cmp64(lir::ICmp::GtU),
        Node::Op(Op::Select),
    ];
    assert(nv(v@) =~= es(super::lower::dbl_val(f)));
    v
}

/// [`super::lower::num_test`].
pub fn num_test() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::num_test()),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = snoc(cat(dbl_test(1), tag_test(1)), bin32(lir::IBin::Or));
    let v = cat(cat(v, dbl_test(2)), tag_test(2));
    let v = snoc(snoc(v, bin32(lir::IBin::Or)), bin32(lir::IBin::And));
    let v = cat(cat(v, tag_test(1)), tag_test(2));
    let v = snoc(snoc(snoc(v, bin32(lir::IBin::And)), un(lir::UnOp::I32Eqz)), bin32(lir::IBin::And));
    assert(nv(v@) =~= es(super::lower::num_test()));
    v
}

/// [`super::lower::cvt_sel`].
pub fn cvt_sel(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::cvt_sel(x as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = vec![
        local_get(x),
        un(lir::UnOp::I32WrapI64),
        un(lir::UnOp::F64ConvertI32S),
        un(lir::UnOp::I64ReinterpretF64),
        local_get(x),
    ];
    let v = snoc(snoc(cat(v, tag_test(x)), Node::Op(Op::Select)), local_set(x));
    assert(nv(v@) =~= es(super::lower::cvt_sel(x as nat)));
    v
}

/// [`super::lower::dbl_try`].
pub fn dbl_try(f: lir::FBin, dst: u32, a: u32, b: u32) -> (r: Node)
    ensures
        r@ == super::fnspec::erase(super::lower::dbl_try(f, dst as nat, a as nat, b as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let ghost dv = super::lower::dbl_val(f);
    let ghost arms = (super::lower::cvt_sel(1) + super::lower::cvt_sel(2) + super::lower::store_ins(
        reg_off(dst as nat),
        dv,
    )).push(lir::Instr::Br(1));
    let arm = cat(cat(cvt_sel(1), cvt_sel(2)), store_ins(roff(dst), dbl_val(f), Ghost(dv)));
    let arm = snoc(arm, Node::Br(1));
    assert(nv(arm@) =~= es(arms));
    let arm = chain_e(arm, Ghost(arms));
    let ghost alls = super::lower::operands_ins(a as nat, b as nat) + super::lower::num_test() + seq![
        lir::Instr::If(
            super::lower::bt0(),
            Box::new(super::run::chain(arms)),
            Box::new(lir::Instr::Nop),
        ),
    ];
    let v = snoc(cat(operands_ins(a, b), num_test()), if_(arm, nop()));
    proof {
        reveal_with_fuel(super::fnspec::erase, 2);
        assert(es(alls) =~= es(super::lower::operands_ins(a as nat, b as nat) + super::lower::num_test()).push(
            super::fnspec::erase(alls.last()),
        ));
        assert(alls.last() == lir::Instr::If(
            super::lower::bt0(),
            Box::new(super::run::chain(arms)),
            Box::new(lir::Instr::Nop),
        ));
    }
    assert(nv(v@) =~= es(alls));
    chain_e(v, Ghost(alls))
}

/// [`super::lower::lower_dbl`].
pub fn lower_dbl(f: lir::FBin, dst: u32, a: u32, b: u32, rest: Node, Ghost(rs): Ghost<lir::Instr>) -> (r: Node)
    requires
        rest@ == super::fnspec::erase(rs),
    ensures
        r@ == super::fnspec::erase(super::lower::lower_dbl(f, dst as nat, a as nat, b as nat, rs)),
{
    proof {
        reveal_with_fuel(super::fnspec::erase, 3);
    }
    Node::Block(Box::new(then(dbl_try(f, dst, a, b), rest)))
}

// ============================================================================
// Section: `blocks`'s shapes
// ============================================================================

/// [`super::blocks::gx`], with `h` the op's handler's index.
pub fn gx(h: u32, pc: u32, Ghost(op): Ghost<js::Op>) -> (r: Node)
    requires
        h as nat == handler_index(js::op_handler(op)),
    ensures
        r@ == super::fnspec::erase(super::blocks::gx(op, pc as nat)),
{
    let ghost exs = super::lower::exit_ins(js::op_handler(op), pc as nat);
    let e = chain_e(exit_ins(h, pc, Ghost(js::op_handler(op))), Ghost(exs));
    proof {
        reveal_with_fuel(super::fnspec::erase, 2);
    }
    if_(nop(), e)
}

/// [`super::blocks::guarded`].
pub fn guarded(
    p: Vec<Node>,
    Ghost(ps): Ghost<Seq<lir::Instr>>,
    h: u32,
    pc: u32,
    Ghost(op): Ghost<js::Op>,
    rest: Node,
    Ghost(rs): Ghost<lir::Instr>,
) -> (r: Node)
    requires
        nv(p@) == es(ps),
        h as nat == handler_index(js::op_handler(op)),
        rest@ == super::fnspec::erase(rs),
    ensures
        r@ == super::fnspec::erase(super::blocks::guarded(ps, op, pc as nat, rs)),
{
    proof {
        reveal_with_fuel(super::fnspec::erase, 3);
    }
    then(chain_e(p, Ghost(ps)), then(gx(h, pc, Ghost(op)), rest))
}


/// [`super::blocks::un_pre`].
pub fn un_pre(src: u32, fl: Vec<Node>, Ghost(fs): Ghost<Seq<lir::Instr>>) -> (r: Vec<Node>)
    requires
        nv(fl@) == es(fs),
    ensures
        nv(r@) == es(super::blocks::un_pre(src as nat, fs)),
{
    broadcast use lemma_nv_es_add;

    let s1 = vec![
        local_set(1),
    ];
    assert(nv(s1@) =~= es(seq![lir::Instr::LocalSet(1)]));
    cat(load_ins(roff(src)), cat(s1, fl))
}



// ============================================================================
// Section: comparisons, bitwise ops, shifts
// ============================================================================

/// [`super::intcmp::cmp_icmp`].
pub fn cmp_icmp(k: u32) -> (r: lir::ICmp)
    ensures
        r == super::intcmp::cmp_icmp(k as nat),
{
    if k == 0 {
        lir::ICmp::LtS
    } else if k == 1 {
        lir::ICmp::LeS
    } else if k == 2 {
        lir::ICmp::GtS
    } else if k == 3 {
        lir::ICmp::GeS
    } else if k == 4 {
        lir::ICmp::Eq
    } else {
        lir::ICmp::Ne
    }
}

/// [`super::intcmp::cmp_val`].
pub fn cmp_val(k: u32) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::intcmp::cmp_val(k as nat)),
{
    broadcast use lemma_nv_es_add;

    let t = vec![
        cmp64(cmp_icmp(k)),
        un(lir::UnOp::I64ExtendI32U),
        i64c(js::FALSE),
        bin64(lir::IBin::Add),
    ];
    assert(nv(t@) =~= es(super::intcmp::cmp_tail(k as nat)));
    cat(sext_local(1), cat(sext_local(2), t))
}

/// [`super::bitops::bit_ibin`].
pub fn bit_ibin(k: u32) -> (r: lir::IBin)
    ensures
        r == super::bitops::bit_ibin(k as nat),
{
    if k == 0 {
        lir::IBin::And
    } else if k == 1 {
        lir::IBin::Or
    } else if k == 2 {
        lir::IBin::Xor
    } else if k == 3 {
        lir::IBin::Shl
    } else {
        lir::IBin::ShrS
    }
}

/// [`super::bitops::bit_val`].
pub fn bit_val(k: u32) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::bitops::bit_val(k as nat)),
{
    broadcast use lemma_nv_es_add;

    let mut t = Vec::new();
    if k >= 3 {
        t.push(i64c(31));
        t.push(bin64(lir::IBin::And));
    }
    t.push(bin64(bit_ibin(k)));
    t.push(i64c(0xFFFF_FFFF));
    t.push(bin64(lir::IBin::And));
    t.push(i64c(0xFFF9_0000_0000_0000));
    t.push(bin64(lir::IBin::Or));
    assert(nv(t@) =~= es(super::bitops::bit_tail(k as nat)));
    cat(sext_local(1), cat(sext_local(2), t))
}

/// [`super::ushr::ushr_ex`] (`ex`) or [`super::ushr::ushr_val`].
pub fn ushr_ins(ex: bool) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(if ex { super::ushr::ushr_ex() } else { super::ushr::ushr_val() }),
{
    let mut v = vec![
        local_get(1),
        i64c(0xFFFF_FFFF),
        bin64(lir::IBin::And),
        local_get(2),
        i64c(31),
        bin64(lir::IBin::And),
        bin64(lir::IBin::ShrU),
    ];
    if ex {
        v.push(i64c(0x8000_0000));
        v.push(cmp64(lir::ICmp::LtU));
        v.push(bin32(lir::IBin::And));
        assert(nv(v@) =~= es(super::ushr::ushr_ex()));
    } else {
        v.push(i64c(0xFFFF_FFFF));
        v.push(bin64(lir::IBin::And));
        v.push(i64c(0xFFF9_0000_0000_0000));
        v.push(bin64(lir::IBin::Or));
        assert(nv(v@) =~= es(super::ushr::ushr_val()));
    }
    v
}

} // verus!
