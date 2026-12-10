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
fn cat(a: Vec<Node>, b: Vec<Node>) -> (r: Vec<Node>)
    ensures
        r@ == a@ + b@,
{
    let mut a = a;
    let mut b = b;
    a.append(&mut b);
    a
}

/// `v` and `n` after it.
fn snoc(v: Vec<Node>, n: Node) -> (r: Vec<Node>)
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
    while v.len() > 0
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
fn then(a: Node, b: Node) -> (r: Node)
    ensures
        r@ == super::run::then(a@, b@),
{
    Node::Then(Box::new(a), Box::new(b))
}

/// `if` with the empty block type.
fn if_(t: Node, e: Node) -> (r: Node)
    ensures
        r@ == lir::Instr::If(super::lower::bt0(), Box::new(t@), Box::new(e@)),
{
    Node::If(Box::new(t), Box::new(e))
}

// ============================================================================
// Section: one instruction
// ============================================================================

/// [`super::lower::i64c`].
fn i64c(n: u64) -> (r: Node)
    ensures
        r@ == super::lower::i64c(n),
{
    Node::Op(Op::Const(lir::Val::I64(n)))
}

/// `local.get x`.
fn local_get(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalGet(x as nat),
{
    Node::Op(Op::LocalGet(x))
}

/// `local.set x`.
fn local_set(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalSet(x as nat),
{
    Node::Op(Op::LocalSet(x))
}

/// `local.tee x`.
fn local_tee(x: usize) -> (r: Node)
    ensures
        r@ == lir::Instr::LocalTee(x as nat),
{
    Node::Op(Op::LocalTee(x))
}

/// An `i64` operation.
fn bin64(b: lir::IBin) -> (r: Node)
    ensures
        r@ == lir::Instr::Bin(lir::BinOp::I64(b)),
{
    Node::Op(Op::Bin(lir::BinOp::I64(b)))
}

/// An `i32` operation.
fn bin32(b: lir::IBin) -> (r: Node)
    ensures
        r@ == lir::Instr::Bin(lir::BinOp::I32(b)),
{
    Node::Op(Op::Bin(lir::BinOp::I32(b)))
}

/// [`super::lower::cmp64`].
fn cmp64(o: lir::ICmp) -> (r: Node)
    ensures
        r@ == super::lower::cmp64(o),
{
    Node::Op(Op::Bin(lir::BinOp::I64Cmp(o)))
}

/// A unary operation.
fn un(u: lir::UnOp) -> (r: Node)
    ensures
        r@ == lir::Instr::Un(u),
{
    Node::Op(Op::Un(u))
}

/// `nop`.
fn nop() -> (r: Node)
    ensures
        r@ == lir::Instr::Nop,
{
    Node::Op(Op::Nop)
}

/// A bounds check of 8 bytes of `region`, exiting with `code`.
fn bc(region: usize, code: u32) -> (r: Node)
    ensures
        r@ == (lir::Instr::BoundsCheck { region: region as nat, size: 8, code: code as nat }),
{
    Node::Mem(MemOp::BoundsCheck { region, size: 8, code })
}

/// An `i64` load from `region`.
fn ld(region: usize) -> (r: Node)
    ensures
        r@ == (lir::Instr::Load { region: region as nat, ty: lir::Ty::I64 }),
{
    Node::Mem(MemOp::Load { region, ty: MTy::I64 })
}

/// An `i64` store to `region`.
fn st(region: usize) -> (r: Node)
    ensures
        r@ == (lir::Instr::Store { region: region as nat, ty: lir::Ty::I64 }),
{
    Node::Mem(MemOp::Store { region, ty: MTy::I64 })
}

// ============================================================================
// Section: `lower`'s blocks
// ============================================================================

/// [`super::lower::addr_ins`].
fn addr_ins(off: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::addr_ins(off as nat)),
{
    let mut v = Vec::new();
    v.push(local_get(0));
    v.push(i64c(off));
    v.push(bin64(lir::IBin::Add));
    v.push(bc(0, 1000));
    assert(nv(v@) =~= es(super::lower::addr_ins(off as nat)));
    v
}

/// [`super::lower::load_ins`].
fn load_ins(off: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::load_ins(off as nat)),
{
    broadcast use lemma_nv_es_push;

    let v = snoc(addr_ins(off), ld(0));
    assert(nv(v@) =~= es(super::lower::load_ins(off as nat)));
    v
}

/// [`super::lower::store_ins`].
fn store_ins(off: u64, val: Vec<Node>, Ghost(sv): Ghost<Seq<lir::Instr>>) -> (r: Vec<Node>)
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
fn roff(r: u32) -> (o: u64)
    ensures
        o as nat == reg_off(r as nat),
{
    (4 + r as u64) * 8
}

/// [`super::lower::exit_ins`], with `h` the handler's index.
fn exit_ins(h: u32, pc: u32, Ghost(hid): Ghost<js::HandlerId>) -> (r: Vec<Node>)
    requires
        h as nat == handler_index(hid),
    ensures
        nv(r@) == es(super::lower::exit_ins(hid, pc as nat)),
{
    let mut v = Vec::new();
    v.push(Node::Op(Op::Const(lir::Val::I32(pc))));
    v.push(Node::Exit(h, 1));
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
fn set_const(dst: u32, c: u64) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::set_const(dst as nat, c)),
{
    let mut val = Vec::new();
    val.push(i64c(c));
    let ghost sv = seq![super::lower::i64c(c)];
    assert(nv(val@) =~= es(sv));
    store_ins(roff(dst), val, Ghost(sv))
}

/// [`super::lower::jump_if_is`].
fn jump_if_is(src: u32, c: u64, eq: bool, lbl: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::jump_if_is(src as nat, c, eq, lbl as nat)),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let mut t = Vec::new();
    t.push(i64c(c));
    t.push(cmp64(if eq { lir::ICmp::Eq } else { lir::ICmp::Ne }));
    t.push(Node::BrIf(lbl));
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
fn nullish_rest(not_nullish: bool, lbl: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::nullish_rest(not_nullish, lbl as nat)),
{
    let o1 = if not_nullish { lir::ICmp::Ne } else { lir::ICmp::Eq };
    let o2 = if not_nullish { lir::ICmp::Ne } else { lir::ICmp::Eq };
    let comb = if not_nullish { lir::IBin::And } else { lir::IBin::Or };
    let mut v = Vec::new();
    v.push(local_tee(1));
    v.push(i64c(0xFFFA_0000_0000_0000));
    v.push(cmp64(o1));
    v.push(local_get(1));
    v.push(i64c(0xFFFA_0000_0000_0001));
    v.push(cmp64(o2));
    v.push(bin32(comb));
    v.push(Node::BrIf(lbl));
    assert(nv(v@) =~= es(super::lower::nullish_rest(not_nullish, lbl as nat)));
    v
}

/// [`super::lower::tag_test`].
fn tag_test(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::tag_test(x as nat)),
{
    let mut v = Vec::new();
    v.push(local_get(x));
    v.push(i64c(32));
    v.push(bin64(lir::IBin::ShrU));
    v.push(i64c(0xFFF9_0000));
    v.push(cmp64(lir::ICmp::Eq));
    assert(nv(v@) =~= es(super::lower::tag_test(x as nat)));
    v
}

/// [`super::lower::operands_ins`].
fn operands_ins(a: u32, b: u32) -> (r: Vec<Node>)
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
fn guard1_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::guard1_ins()),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let v = snoc(cat(tag_test(1), tag_test(2)), bin32(lir::IBin::And));
    assert(nv(v@) =~= es(super::lower::guard1_ins()));
    v
}

/// [`super::lower::sext_local`].
fn sext_local(x: usize) -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::sext_local(x as nat)),
{
    let mut v = Vec::new();
    v.push(local_get(x));
    v.push(un(lir::UnOp::I32WrapI64));
    v.push(un(lir::UnOp::I64ExtendI32S));
    assert(nv(v@) =~= es(super::lower::sext_local(x as nat)));
    v
}

/// [`super::arith::ibin_of`].
fn ibin_of(k: u32) -> (r: lir::IBin)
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
fn compute_ins(k: u32) -> (r: Vec<Node>)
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
fn fits_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::fits_ins()),
{
    let mut v = Vec::new();
    v.push(local_get(3));
    v.push(un(lir::UnOp::I32WrapI64));
    v.push(un(lir::UnOp::I64ExtendI32S));
    v.push(local_get(3));
    v.push(cmp64(lir::ICmp::Eq));
    assert(nv(v@) =~= es(super::lower::fits_ins()));
    v
}

/// [`super::lower::mul_tail_ins`].
fn mul_tail_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::mul_tail_ins()),
{
    broadcast use lemma_nv_es_add, lemma_nv_es_push;

    let mut a = Vec::new();
    a.push(local_get(3));
    a.push(un(lir::UnOp::I64Eqz));
    let mut b = Vec::new();
    b.push(bin64(lir::IBin::Or));
    b.push(i64c(0));
    b.push(cmp64(lir::ICmp::LtS));
    b.push(bin32(lir::IBin::And));
    b.push(un(lir::UnOp::I32Eqz));
    b.push(bin32(lir::IBin::And));
    let v = cat(cat(cat(a, sext_local(1)), sext_local(2)), b);
    assert(nv(v@) =~= es(super::lower::mul_tail_ins()));
    v
}

/// [`super::lower::guard2_ins`].
fn guard2_ins(k: u32) -> (r: Vec<Node>)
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
fn tagged_ins() -> (r: Vec<Node>)
    ensures
        nv(r@) == es(super::lower::tagged_ins()),
{
    let mut v = Vec::new();
    v.push(local_get(3));
    v.push(i64c(0xFFFF_FFFF));
    v.push(bin64(lir::IBin::And));
    v.push(i64c(0xFFF9_0000_0000_0000));
    v.push(bin64(lir::IBin::Or));
    assert(nv(v@) =~= es(super::lower::tagged_ins()));
    v
}

/// `chain` of a list, with the erasure moved out.
fn chain_e(v: Vec<Node>, Ghost(sv): Ghost<Seq<lir::Instr>>) -> (r: Node)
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
fn lower_arith(k: u32, dst: u32, a: u32, b: u32, h: u32, pc: u32, Ghost(hid): Ghost<js::HandlerId>) -> (r: Node)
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

} // verus!
