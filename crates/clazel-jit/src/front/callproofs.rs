//! The proof that the lowering of `Call` ([`super::calllower`]) meets its
//! contract, [`super::contract::lowers_c`]: from a state related by
//! [`super::callspec::rel_c`], it pushes the callee's frame as `step`'s fast
//! path does and leaves through the call exit, or exits to the handler from
//! the state as it was.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

// ============================================================================
// Section: the call cache's words
// ============================================================================

/// The call-cache word at byte `off`, as the `u64` LIR loads.
pub open spec fn ccw(lay: lir::Layout, m: lir::Mem, off: nat) -> u64 {
    super::callspec::cword(lay, m, off) as u64
}

/// [`super::calllower::cc_ld`]: push the word at byte `off` of the call
/// cache.
pub proof fn lemma_cc_ld(lay: lir::Layout, st: lir::St, off: nat)
    requires
        lay.len() >= 5,
        lir::layout_wf(lay),
        off + 8 <= lay[4].bound,
    ensures
        super::run::exec(lay, super::calllower::cc_ld(off), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(ccw(lay, st.mem, off)))),
        ),
{
    let ins = super::calllower::cc_ld(off);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(off as u64)));
    assert(lay[4].base + lay[4].bound <= 0x1_0000_0000_0000_0000);
    assert((off as u64) as nat == off);
    assert(ins.skip(1) =~= seq![
        lir::Instr::BoundsCheck { region: 4, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 4, ty: lir::Ty::I64 },
    ]);
    super::propproofs::lemma_check_load(lay, 4, s1, off as u64, super::lower::bounds_code());
    reveal_with_fuel(super::run::exec, 2);
    assert(lir::below(s1.stack, 1) =~= st.stack);
}

/// A store of 8 bytes inside region 0 leaves every word of the call cache
/// alone.
pub proof fn lemma_cc_other(lay: lir::Layout, m: lir::Mem, a: nat, v: nat, off: nat)
    requires
        lay.len() >= 5,
        lay[0].base <= a,
        a + 8 <= lay[0].base + lay[0].bound,
        off + 8 <= lay[4].bound,
        lay[0].base + lay[0].bound <= lay[4].base || lay[4].base + lay[4].bound <= lay[0].base,
    ensures
        super::callspec::cword(lay, lir::write_le(m, a, v, 8), off) == super::callspec::cword(lay, m, off),
{
    super::lirmem::lemma_read_le_other(m, a, v, 8, lay[4].base + off, 8);
}

// ============================================================================
// Section: small stack pieces
// ============================================================================

/// A comparison's flag.
pub open spec fn bc(c: lir::ICmp, x: u64, y: u64) -> u32 {
    lir::bool_i32(lir::icmp(c, 64, x as int, y as int))
}

/// `i64.const k`, then a comparison: the flag of the word below against `k`.
pub proof fn lemma_k_cmp(lay: lir::Layout, st: lir::St, base: Seq<lir::Val>, x: u64, k: u64, c: lir::ICmp)
    requires
        st.stack == base.push(lir::Val::I64(x)),
    ensures
        super::run::exec(lay, seq![super::lower::i64c(k), super::lower::cmp64(c)], st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I32(bc(c, x, k)))),
        ),
{
    broadcast use super::blocks::lemma_below_push2;

    let ins = seq![super::lower::i64c(k), super::lower::cmp64(c)];
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(k)));
    assert(ins.skip(1) =~= seq![super::lower::cmp64(c)]);
    assert(ins.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s1.stack[s1.stack.len() - 2] == lir::Val::I64(x));
    reveal_with_fuel(super::run::exec, 3);
}

/// A comparison of the two words on top, then `i32.and` with the flag below
/// them.
pub proof fn lemma_cmp_and(
    lay: lir::Layout,
    st: lir::St,
    base: Seq<lir::Val>,
    f: u32,
    x: u64,
    y: u64,
    c: lir::ICmp,
)
    requires
        st.stack == base.push(lir::Val::I32(f)).push(lir::Val::I64(x)).push(lir::Val::I64(y)),
    ensures
        super::run::exec(lay, seq![super::lower::cmp64(c), super::calllower::and32()], st)
            == lir::Outcome::Normal(st.with_stack(base.push(lir::Val::I32(super::propproofs::andf(f, bc(c, x, y)))))),
{
    broadcast use super::blocks::lemma_below_push2;

    let ins = seq![super::lower::cmp64(c), super::calllower::and32()];
    let s1 = st.with_stack(base.push(lir::Val::I32(f)).push(lir::Val::I32(bc(c, x, y))));
    assert(st.stack[st.stack.len() - 2] == lir::Val::I64(x));
    assert(lir::below(st.stack, 2) == base.push(lir::Val::I32(f)));
    assert(s1.stack[s1.stack.len() - 2] == lir::Val::I32(f));
    assert(ins.skip(1) =~= seq![super::calllower::and32()]);
    assert(ins.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    reveal_with_fuel(super::run::exec, 3);
}

/// `i64.const k`, a comparison, `i32.and`: the flag below and-ed with the
/// word below against `k`.
pub proof fn lemma_k_cmp_and(
    lay: lir::Layout,
    st: lir::St,
    base: Seq<lir::Val>,
    f: u32,
    x: u64,
    k: u64,
    c: lir::ICmp,
)
    requires
        st.stack == base.push(lir::Val::I32(f)).push(lir::Val::I64(x)),
    ensures
        super::run::exec(lay, seq![super::lower::i64c(k), super::lower::cmp64(c), super::calllower::and32()], st)
            == lir::Outcome::Normal(st.with_stack(base.push(lir::Val::I32(super::propproofs::andf(f, bc(c, x, k)))))),
{
    let ins = seq![super::lower::i64c(k), super::lower::cmp64(c), super::calllower::and32()];
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(k)));
    assert(ins.skip(1) =~= seq![super::lower::cmp64(c), super::calllower::and32()]);
    lemma_cmp_and(lay, s1, base, f, x, k, c);
    reveal_with_fuel(super::run::exec, 2);
}

/// `i64.const k`: push it.
pub proof fn lemma_k(lay: lir::Layout, st: lir::St, k: u64)
    ensures
        super::run::exec(lay, seq![super::lower::i64c(k)], st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(k))),
        ),
{
    let ins = seq![super::lower::i64c(k)];
    assert(ins.skip(1) =~= Seq::<lir::Instr>::empty());
    reveal_with_fuel(super::run::exec, 2);
}

/// The sum test: add the two words on top, keep the sum in local 1, compare
/// it with [`super::callspec::max_fill`], and with the flag below.
pub open spec fn sum_ins() -> Seq<lir::Instr> {
    seq![
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::LocalTee(1),
        super::lower::i64c(super::callspec::max_fill() as u64),
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ]
}

/// `i64.add`.
pub open spec fn add64(x: u64, y: u64) -> u64 {
    lir::ibin64(lir::IBin::Add, x, y)
}

/// [`sum_ins`].
pub proof fn lemma_sum(lay: lir::Layout, st: lir::St, base: Seq<lir::Val>, f: u32, x: u64, y: u64)
    requires
        st.stack == base.push(lir::Val::I32(f)).push(lir::Val::I64(x)).push(lir::Val::I64(y)),
        st.locals.len() > 1,
    ensures
        super::run::exec(lay, sum_ins(), st) == lir::Outcome::Normal(
            lir::St {
                stack: base.push(lir::Val::I32(super::propproofs::andf(f, bc(lir::ICmp::LeU, add64(x, y), 16)))),
                locals: st.locals.update(1, lir::Val::I64(add64(x, y))),
                mem: st.mem,
            },
        ),
{
    broadcast use super::blocks::lemma_below_push2;

    let ins = sum_ins();
    let a = add64(x, y);
    let s1 = st.with_stack(base.push(lir::Val::I32(f)).push(lir::Val::I64(a)));
    let s2 = s1.with_locals(st.locals.update(1, lir::Val::I64(a)));
    assert(st.stack[st.stack.len() - 2] == lir::Val::I64(x));
    assert(lir::below(st.stack, 2) == base.push(lir::Val::I32(f)));
    assert(ins.skip(1).skip(1) =~= seq![
        super::lower::i64c(16),
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ]);
    lemma_k_cmp_and(lay, s2, base, f, a, 16, lir::ICmp::LeU);
    assert(s1.stack.last() == lir::Val::I64(a));
    reveal_with_fuel(super::run::exec, 3);
}

// ============================================================================
// Section: the hit flag
// ============================================================================

/// The byte offset of site `k`'s entry, and of its words.
pub open spec fn eo(k: nat, j: nat) -> nat {
    super::callspec::site_off(k) + 8 * j
}

/// The prefixes of [`super::calllower::call_flag`], as it is written.
pub open spec fn fa(k: nat, callee: nat) -> Seq<lir::Instr> {
    super::calllower::cc_ld(0) + seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne)]
        + super::lower::load_ins(reg_off(callee)) + super::calllower::cc_ld(super::callspec::site_off(k))
        + seq![super::lower::cmp64(lir::ICmp::Eq), super::calllower::and32()]
}

/// The next prefix.
pub open spec fn fb(k: nat, callee: nat, argc: nat) -> Seq<lir::Instr> {
    let e = super::callspec::site_off(k);
    fa(k, callee) + super::calllower::cc_ld(e) + seq![
        super::lower::i64c(0),
        super::lower::cmp64(lir::ICmp::Ne),
        super::calllower::and32(),
    ] + seq![super::lower::i64c(argc as u64)] + super::calllower::cc_ld(e + 16) + seq![
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ]
}

/// The next prefix.
pub open spec fn fc(k: nat, callee: nat, argc: nat) -> Seq<lir::Instr> {
    let e = super::callspec::site_off(k);
    let m = super::callspec::max_fill() as u64;
    fb(k, callee, argc) + super::calllower::cc_ld(e + 16) + seq![
        super::lower::i64c(m),
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ] + super::calllower::cc_ld(e + 24) + seq![
        super::lower::i64c(m),
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ]
}

/// The whole flag, as [`super::calllower::call_flag`] is written.
pub open spec fn fd(k: nat, callee: nat, argc: nat) -> Seq<lir::Instr> {
    let e = super::callspec::site_off(k);
    let m = super::callspec::max_fill() as u64;
    fc(k, callee, argc) + super::calllower::cc_ld(e + 16) + super::calllower::cc_ld(e + 24) + seq![
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::LocalTee(1),
        super::lower::i64c(m),
        super::lower::cmp64(lir::ICmp::LeU),
        super::calllower::and32(),
    ] + super::calllower::cc_ld(8) + seq![
        super::lower::i64c(js::ret_limit() as u64),
        super::lower::cmp64(lir::ICmp::LtU),
        super::calllower::and32(),
    ]
}

/// The flag is [`fd`].
pub proof fn lemma_flag_is(k: nat, callee: nat, argc: nat)
    ensures
        super::calllower::call_flag(k, callee, argc) == fd(k, callee, argc),
{
}

/// What the flag's run may assume: the cache entry of site `k` inside
/// region 4, the callee register inside the frame.
pub open spec fn flag_pre(lay: lir::Layout, s: js::State, st: lir::St, k: nat, callee: nat) -> bool {
    &&& rel(lay, s, st)
    &&& lay.len() >= 5
    &&& super::callspec::site_off(k) + 32 <= lay[4].bound
    &&& super::frame::slot_ok(s, reg_off(callee))
}

/// The flag after [`fa`].
pub open spec fn flag_a(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat, callee: nat) -> u32 {
    super::propproofs::andf(
        bc(lir::ICmp::Ne, ccw(lay, m, 0), 0),
        bc(lir::ICmp::Eq, js::reg(s, callee), ccw(lay, m, eo(k, 0))),
    )
}

/// The flag after [`fb`].
pub open spec fn flag_b(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat, callee: nat, argc: nat) -> u32 {
    super::propproofs::andf(
        super::propproofs::andf(flag_a(lay, s, m, k, callee), bc(lir::ICmp::Ne, ccw(lay, m, eo(k, 0)), 0)),
        bc(lir::ICmp::LeU, argc as u64, ccw(lay, m, eo(k, 2))),
    )
}

/// The flag after [`fc`].
pub open spec fn flag_c(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat, callee: nat, argc: nat) -> u32 {
    super::propproofs::andf(
        super::propproofs::andf(flag_b(lay, s, m, k, callee, argc), bc(lir::ICmp::LeU, ccw(lay, m, eo(k, 2)), 16)),
        bc(lir::ICmp::LeU, ccw(lay, m, eo(k, 3)), 16),
    )
}

/// The sum the flag keeps in local 1.
pub open spec fn nsum(lay: lir::Layout, m: lir::Mem, k: nat) -> u64 {
    add64(ccw(lay, m, eo(k, 2)), ccw(lay, m, eo(k, 3)))
}

/// The whole flag.
pub open spec fn flag_d(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat, callee: nat, argc: nat) -> u32 {
    super::propproofs::andf(
        super::propproofs::andf(flag_c(lay, s, m, k, callee, argc), bc(lir::ICmp::LeU, nsum(lay, m, k), 16)),
        bc(lir::ICmp::LtU, ccw(lay, m, 8), js::ret_limit() as u64),
    )
}

/// [`fa`] pushes [`flag_a`].
pub proof fn lemma_fa(lay: lir::Layout, s: js::State, st: lir::St, k: nat, callee: nat)
    requires
        flag_pre(lay, s, st, k, callee),
        st.stack == Seq::<lir::Val>::empty(),
    ensures
        super::run::exec(lay, fa(k, callee), st) == lir::Outcome::Normal(
            st.with_stack(seq![lir::Val::I32(flag_a(lay, s, st.mem, k, callee))]),
        ),
{
    let e = super::callspec::site_off(k);
    let m = st.mem;
    let emp = Seq::<lir::Val>::empty();
    let p0 = super::calllower::cc_ld(0);
    let q0 = seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne)];
    let p1 = p0 + q0;
    let q2 = super::lower::load_ins(reg_off(callee));
    let p2 = p1 + q2;
    let q3 = super::calllower::cc_ld(e);
    let p3 = p2 + q3;
    let q4 = seq![super::lower::cmp64(lir::ICmp::Eq), super::calllower::and32()];
    assert(fa(k, callee) == p3 + q4);
    let f0 = bc(lir::ICmp::Ne, ccw(lay, m, 0), 0);
    // p0
    lemma_cc_ld(lay, st, 0);
    let s0 = st.with_stack(emp.push(lir::Val::I64(ccw(lay, m, 0))));
    // q0
    lemma_k_cmp(lay, s0, emp, ccw(lay, m, 0), 0, lir::ICmp::Ne);
    super::run::lemma_exec_concat(lay, p0, q0, st);
    let s1 = st.with_stack(emp.push(lir::Val::I32(f0)));
    // q2
    super::frame::lemma_exec_load(lay, s, s1, reg_off(callee));
    super::run::lemma_exec_concat(lay, p1, q2, st);
    let r = js::reg(s, callee);
    assert(s.region[(s.fp + reg_off(callee) / 8) as int] == r);
    let s2 = st.with_stack(emp.push(lir::Val::I32(f0)).push(lir::Val::I64(r)));
    // q3
    lemma_cc_ld(lay, s2, e);
    super::run::lemma_exec_concat(lay, p2, q3, st);
    let s3 = st.with_stack(emp.push(lir::Val::I32(f0)).push(lir::Val::I64(r)).push(lir::Val::I64(ccw(lay, m, e))));
    // q4
    lemma_cmp_and(lay, s3, emp, f0, r, ccw(lay, m, e), lir::ICmp::Eq);
    super::run::lemma_exec_concat(lay, p3, q4, st);
    assert(eo(k, 0) == e);
    assert(emp.push(lir::Val::I32(flag_a(lay, s, m, k, callee))) =~= seq![lir::Val::I32(flag_a(lay, s, m, k, callee))]);
}

/// [`fb`] pushes [`flag_b`].
pub proof fn lemma_fb(lay: lir::Layout, s: js::State, st: lir::St, k: nat, callee: nat, argc: nat)
    requires
        flag_pre(lay, s, st, k, callee),
        st.stack == Seq::<lir::Val>::empty(),
    ensures
        super::run::exec(lay, fb(k, callee, argc), st) == lir::Outcome::Normal(
            st.with_stack(seq![lir::Val::I32(flag_b(lay, s, st.mem, k, callee, argc))]),
        ),
{
    let e = super::callspec::site_off(k);
    let m = st.mem;
    let emp = Seq::<lir::Val>::empty();
    let p0 = fa(k, callee);
    lemma_fa(lay, s, st, k, callee);
    let fa0 = flag_a(lay, s, m, k, callee);
    let w0 = ccw(lay, m, e);
    let w2 = ccw(lay, m, e + 16);
    let q1 = super::calllower::cc_ld(e);
    let p1 = p0 + q1;
    let q2 = seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne), super::calllower::and32()];
    let p2 = p1 + q2;
    let q3 = seq![super::lower::i64c(argc as u64)];
    let p3 = p2 + q3;
    let q4 = super::calllower::cc_ld(e + 16);
    let p4 = p3 + q4;
    let q5 = seq![super::lower::cmp64(lir::ICmp::LeU), super::calllower::and32()];
    assert(fb(k, callee, argc) == p4 + q5);
    let s0 = st.with_stack(emp.push(lir::Val::I32(fa0)));
    assert(seq![lir::Val::I32(fa0)] =~= emp.push(lir::Val::I32(fa0)));
    lemma_cc_ld(lay, s0, e);
    super::run::lemma_exec_concat(lay, p0, q1, st);
    let s1 = st.with_stack(emp.push(lir::Val::I32(fa0)).push(lir::Val::I64(w0)));
    lemma_k_cmp_and(lay, s1, emp, fa0, w0, 0, lir::ICmp::Ne);
    super::run::lemma_exec_concat(lay, p1, q2, st);
    let f1 = super::propproofs::andf(fa0, bc(lir::ICmp::Ne, w0, 0));
    let s2 = st.with_stack(emp.push(lir::Val::I32(f1)));
    lemma_k(lay, s2, argc as u64);
    super::run::lemma_exec_concat(lay, p2, q3, st);
    let s3 = st.with_stack(emp.push(lir::Val::I32(f1)).push(lir::Val::I64(argc as u64)));
    lemma_cc_ld(lay, s3, e + 16);
    super::run::lemma_exec_concat(lay, p3, q4, st);
    let s4 = st.with_stack(emp.push(lir::Val::I32(f1)).push(lir::Val::I64(argc as u64)).push(lir::Val::I64(w2)));
    lemma_cmp_and(lay, s4, emp, f1, argc as u64, w2, lir::ICmp::LeU);
    super::run::lemma_exec_concat(lay, p4, q5, st);
    assert(eo(k, 0) == e);
    assert(eo(k, 2) == e + 16);
    assert(emp.push(lir::Val::I32(flag_b(lay, s, m, k, callee, argc))) =~= seq![
        lir::Val::I32(flag_b(lay, s, m, k, callee, argc)),
    ]);
}

/// [`fc`] pushes [`flag_c`].
pub proof fn lemma_fc(lay: lir::Layout, s: js::State, st: lir::St, k: nat, callee: nat, argc: nat)
    requires
        flag_pre(lay, s, st, k, callee),
        st.stack == Seq::<lir::Val>::empty(),
    ensures
        super::run::exec(lay, fc(k, callee, argc), st) == lir::Outcome::Normal(
            st.with_stack(seq![lir::Val::I32(flag_c(lay, s, st.mem, k, callee, argc))]),
        ),
{
    let e = super::callspec::site_off(k);
    let m = st.mem;
    let mf = super::callspec::max_fill() as u64;
    let emp = Seq::<lir::Val>::empty();
    let p0 = fb(k, callee, argc);
    lemma_fb(lay, s, st, k, callee, argc);
    let fb0 = flag_b(lay, s, m, k, callee, argc);
    let w2 = ccw(lay, m, e + 16);
    let w3 = ccw(lay, m, e + 24);
    let q1 = super::calllower::cc_ld(e + 16);
    let p1 = p0 + q1;
    let q2 = seq![super::lower::i64c(mf), super::lower::cmp64(lir::ICmp::LeU), super::calllower::and32()];
    let p2 = p1 + q2;
    let q3 = super::calllower::cc_ld(e + 24);
    let p3 = p2 + q3;
    assert(fc(k, callee, argc) == p3 + q2);
    let s0 = st.with_stack(emp.push(lir::Val::I32(fb0)));
    assert(seq![lir::Val::I32(fb0)] =~= emp.push(lir::Val::I32(fb0)));
    lemma_cc_ld(lay, s0, e + 16);
    super::run::lemma_exec_concat(lay, p0, q1, st);
    let s1 = st.with_stack(emp.push(lir::Val::I32(fb0)).push(lir::Val::I64(w2)));
    lemma_k_cmp_and(lay, s1, emp, fb0, w2, mf, lir::ICmp::LeU);
    super::run::lemma_exec_concat(lay, p1, q2, st);
    let f1 = super::propproofs::andf(fb0, bc(lir::ICmp::LeU, w2, 16));
    let s2 = st.with_stack(emp.push(lir::Val::I32(f1)));
    lemma_cc_ld(lay, s2, e + 24);
    super::run::lemma_exec_concat(lay, p2, q3, st);
    let s3 = st.with_stack(emp.push(lir::Val::I32(f1)).push(lir::Val::I64(w3)));
    lemma_k_cmp_and(lay, s3, emp, f1, w3, mf, lir::ICmp::LeU);
    super::run::lemma_exec_concat(lay, p3, q2, st);
    assert(eo(k, 2) == e + 16);
    assert(eo(k, 3) == e + 24);
    assert(emp.push(lir::Val::I32(flag_c(lay, s, m, k, callee, argc))) =~= seq![
        lir::Val::I32(flag_c(lay, s, m, k, callee, argc)),
    ]);
}

/// The whole flag pushes [`flag_d`], and leaves [`nsum`] in local 1.
pub proof fn lemma_fd(lay: lir::Layout, s: js::State, st: lir::St, k: nat, callee: nat, argc: nat)
    requires
        flag_pre(lay, s, st, k, callee),
        st.stack == Seq::<lir::Val>::empty(),
    ensures
        super::run::exec(lay, fd(k, callee, argc), st) == lir::Outcome::Normal(
            lir::St {
                stack: seq![lir::Val::I32(flag_d(lay, s, st.mem, k, callee, argc))],
                locals: st.locals.update(1, lir::Val::I64(nsum(lay, st.mem, k))),
                mem: st.mem,
            },
        ),
{
    let e = super::callspec::site_off(k);
    let m = st.mem;
    let emp = Seq::<lir::Val>::empty();
    let p0 = fc(k, callee, argc);
    lemma_fc(lay, s, st, k, callee, argc);
    let fc0 = flag_c(lay, s, m, k, callee, argc);
    let w2 = ccw(lay, m, e + 16);
    let w3 = ccw(lay, m, e + 24);
    let w8 = ccw(lay, m, 8);
    let q1 = super::calllower::cc_ld(e + 16);
    let p1 = p0 + q1;
    let q2 = super::calllower::cc_ld(e + 24);
    let p2 = p1 + q2;
    let q3 = sum_ins();
    let p3 = p2 + q3;
    let q4 = super::calllower::cc_ld(8);
    let p4 = p3 + q4;
    let q5 = seq![
        super::lower::i64c(js::ret_limit() as u64),
        super::lower::cmp64(lir::ICmp::LtU),
        super::calllower::and32(),
    ];
    assert(fd(k, callee, argc) == p4 + q5);
    let s0 = st.with_stack(emp.push(lir::Val::I32(fc0)));
    assert(seq![lir::Val::I32(fc0)] =~= emp.push(lir::Val::I32(fc0)));
    lemma_cc_ld(lay, s0, e + 16);
    super::run::lemma_exec_concat(lay, p0, q1, st);
    let s1 = st.with_stack(emp.push(lir::Val::I32(fc0)).push(lir::Val::I64(w2)));
    lemma_cc_ld(lay, s1, e + 24);
    super::run::lemma_exec_concat(lay, p1, q2, st);
    let s2 = st.with_stack(emp.push(lir::Val::I32(fc0)).push(lir::Val::I64(w2)).push(lir::Val::I64(w3)));
    assert(st.locals.len() == nlocals());
    lemma_sum(lay, s2, emp, fc0, w2, w3);
    super::run::lemma_exec_concat(lay, p2, q3, st);
    let f1 = super::propproofs::andf(fc0, bc(lir::ICmp::LeU, add64(w2, w3), 16));
    let l1 = st.locals.update(1, lir::Val::I64(add64(w2, w3)));
    let s3 = lir::St { stack: emp.push(lir::Val::I32(f1)), locals: l1, mem: m };
    lemma_cc_ld(lay, s3, 8);
    super::run::lemma_exec_concat(lay, p3, q4, st);
    let s4 = s3.with_stack(emp.push(lir::Val::I32(f1)).push(lir::Val::I64(w8)));
    lemma_k_cmp_and(lay, s4, emp, f1, w8, js::ret_limit() as u64, lir::ICmp::LtU);
    super::run::lemma_exec_concat(lay, p4, q5, st);
    assert(eo(k, 2) == e + 16);
    assert(eo(k, 3) == e + 24);
    assert(emp.push(lir::Val::I32(flag_d(lay, s, m, k, callee, argc))) =~= seq![
        lir::Val::I32(flag_d(lay, s, m, k, callee, argc)),
    ]);
}

// ============================================================================
// Section: the flag's meaning
// ============================================================================

/// A non-zero flag: every test held.
pub proof fn lemma_flag_facts(lay: lir::Layout, s: js::State, m: lir::Mem, k: nat, callee: nat, argc: nat)
    requires
        flag_d(lay, s, m, k, callee, argc) != 0,
        argc <= super::callspec::max_fill(),
    ensures
        ccw(lay, m, 0) != 0,
        js::reg(s, callee) == ccw(lay, m, eo(k, 0)),
        ccw(lay, m, eo(k, 0)) != 0,
        argc <= ccw(lay, m, eo(k, 2)),
        ccw(lay, m, eo(k, 2)) <= 16,
        ccw(lay, m, eo(k, 3)) <= 16,
        nsum(lay, m, k) == ccw(lay, m, eo(k, 2)) + ccw(lay, m, eo(k, 3)),
        ccw(lay, m, 8) < js::ret_limit(),
{
    let w2 = ccw(lay, m, eo(k, 2));
    let w3 = ccw(lay, m, eo(k, 3));
    let fa0 = flag_a(lay, s, m, k, callee);
    let fb0 = flag_b(lay, s, m, k, callee, argc);
    let fc0 = flag_c(lay, s, m, k, callee, argc);
    let c1 = super::propproofs::andf(fc0, bc(lir::ICmp::LeU, nsum(lay, m, k), 16));
    super::propproofs::lemma_andf(c1, bc(lir::ICmp::LtU, ccw(lay, m, 8), js::ret_limit() as u64));
    super::propproofs::lemma_andf(fc0, bc(lir::ICmp::LeU, nsum(lay, m, k), 16));
    let b1 = super::propproofs::andf(fb0, bc(lir::ICmp::LeU, w2, 16));
    super::propproofs::lemma_andf(b1, bc(lir::ICmp::LeU, w3, 16));
    super::propproofs::lemma_andf(fb0, bc(lir::ICmp::LeU, w2, 16));
    let a1 = super::propproofs::andf(fa0, bc(lir::ICmp::Ne, ccw(lay, m, eo(k, 0)), 0));
    super::propproofs::lemma_andf(a1, bc(lir::ICmp::LeU, argc as u64, w2));
    super::propproofs::lemma_andf(fa0, bc(lir::ICmp::Ne, ccw(lay, m, eo(k, 0)), 0));
    super::propproofs::lemma_andf(
        bc(lir::ICmp::Ne, ccw(lay, m, 0), 0),
        bc(lir::ICmp::Eq, js::reg(s, callee), ccw(lay, m, eo(k, 0))),
    );
    super::frame::lemma_add_small(w2, w3);
    assert((argc as u64) as nat == argc);
}

/// The return address the header's last store computes.
pub proof fn lemma_ret_word(w: u64, p: u64)
    requires
        w < 0x100_0000,
        p < 0x100_0000,
    ensures
        lir::ibin64(lir::IBin::Or, lir::ibin64(lir::IBin::Shl, w, 24), super::calllower::ret_low(p as nat))
            == js::enc_raw(js::pack_ret(w as nat, p as nat)),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(lir::pow2(24) == 0x100_0000);
    assert(lir::pow2(64) == 0x1_0000_0000_0000_0000);
    let x = (w as int) * 0x100_0000;
    assert(0 <= x < 0x1_0000_0000_0000) by (nonlinear_arith)
        requires
            x == (w as int) * 0x100_0000,
            w < 0x100_0000,
    ;
    assert(lir::ibin64(lir::IBin::Shl, w, 24) == x as u64);
    assert(w * 0x100_0000u64 == w << 24) by (bit_vector)
        requires
            w < 0x100_0000,
    ;
    let sh = w << 24;
    assert(x as u64 == sh);
    assert(super::calllower::ret_low(p as nat) == 0xFFFC_0000_0000_0000u64 | p);
    assert(js::pack_ret(w as nat, p as nat) == ((sh | p) & 0xFFFF_FFFF_FFFF));
    assert(js::enc_raw(js::pack_ret(w as nat, p as nat)) == 0xFFFC_0000_0000_0000u64 | (((sh | p) & 0xFFFF_FFFF_FFFF) & 0xFFFF_FFFF_FFFF));
    assert((((sh | p) & 0xFFFF_FFFF_FFFF) & 0xFFFF_FFFF_FFFF) == ((sh | p) & 0xFFFF_FFFF_FFFF)) by (bit_vector);
    assert((w << 24) | (0xFFFC_0000_0000_0000u64 | p) == 0xFFFC_0000_0000_0000u64 | (((w << 24) | p)
        & 0xFFFF_FFFF_FFFF)) by (bit_vector)
        requires
            w < 0x100_0000,
            p < 0x100_0000,
    ;
}

// ============================================================================
// Section: the callee's frame, slot by slot
// ============================================================================

/// The region with the slots of the callee's frame from `nb` up to `t`
/// (exclusive) as `tgt` has them, the others as `r`.
pub open spec fn upto(r: Seq<u64>, tgt: Seq<u64>, nb: nat, t: nat) -> Seq<u64> {
    Seq::new(r.len(), |j: int| if nb <= j && j < t { tgt[j] } else { r[j] })
}

/// `s` with that region.
pub open spec fn sk(s: js::State, tgt: Seq<u64>, nb: nat, t: nat) -> js::State {
    js::State { region: upto(s.region, tgt, nb, t), ..s }
}

/// Nothing stored yet: the state as it was.
pub proof fn lemma_sk_start(s: js::State, tgt: Seq<u64>, nb: nat)
    ensures
        sk(s, tgt, nb, nb) == s,
{
    assert(upto(s.region, tgt, nb, nb) =~= s.region);
}

/// What a store leaves after the address and the value block: the stack and
/// the locals as they were, the slot written.
pub open spec fn stored(lay: lir::Layout, st: lir::St, t: nat, v: u64) -> lir::St {
    lir::St { stack: st.stack, locals: st.locals, mem: lir::write_le(st.mem, slot_addr(lay, t as int), v as nat, 8) }
}

/// One store of the callee's frame: slot `t` gets `tgt[t]`.
pub proof fn lemma_store_step(
    lay: lir::Layout,
    s: js::State,
    tgt: Seq<u64>,
    nb: nat,
    t: nat,
    st: lir::St,
    off: nat,
    val: Seq<lir::Instr>,
    mid: lir::St,
)
    requires
        rel(lay, sk(s, tgt, nb, t), st),
        tgt.len() == s.region.len(),
        nb <= t < s.region.len(),
        off % 8 == 0,
        s.fp + off / 8 == t,
        super::run::exec(lay, val, st.with_stack(st.stack.push(lir::Val::I64((8 * s.fp + off) as u64))))
            == lir::Outcome::Normal(mid),
        mid.stack == st.stack.push(lir::Val::I64((8 * s.fp + off) as u64)).push(lir::Val::I64(tgt[t as int])),
        mid.mem == st.mem,
        mid.locals == st.locals,
    ensures
        super::run::exec(lay, super::lower::store_ins(off, val), st) == lir::Outcome::Normal(
            stored(lay, st, t, tgt[t as int]),
        ),
        rel(lay, sk(s, tgt, nb, t + 1), stored(lay, st, t, tgt[t as int])),
{
    let s0 = sk(s, tgt, nb, t);
    super::frame::lemma_exec_store(lay, s0, st, off, val, tgt[t as int], mid);
    assert(upto(s.region, tgt, nb, t).update(t as int, tgt[t as int]) =~= upto(s.region, tgt, nb, t + 1));
    assert(js::State { region: s0.region.update(t as int, tgt[t as int]), ..s0 } == sk(s, tgt, nb, t + 1));
}

/// A register load from a state with some of the callee's frame written:
/// the caller's register, which is below the callee's frame.
pub proof fn lemma_reg_load(lay: lir::Layout, s: js::State, tgt: Seq<u64>, nb: nat, t: nat, st: lir::St, r: nat)
    requires
        rel(lay, sk(s, tgt, nb, t), st),
        s.fp + js::hdr_slots() + r < nb,
        nb <= s.region.len(),
    ensures
        super::run::exec(lay, super::lower::load_ins(reg_off(r)), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(js::reg(s, r)))),
        ),
{
    super::frame::lemma_exec_load(lay, sk(s, tgt, nb, t), st, reg_off(r));
    assert(reg_off(r) / 8 == js::hdr_slots() + r);
}

/// The value block of the return-address store.
pub open spec fn ret_val(pc: nat) -> Seq<lir::Instr> {
    super::calllower::cc_ld(8) + seq![
        super::lower::i64c(24),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Shl)),
        super::lower::i64c(super::calllower::ret_low(pc)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Or)),
    ]
}

/// [`ret_val`] pushes the return address of the frame at `fp`, `pc`.
pub proof fn lemma_ret_val(lay: lir::Layout, st: lir::St, fp: nat, pc: nat)
    requires
        lay.len() >= 5,
        lir::layout_wf(lay),
        16 <= lay[4].bound,
        ccw(lay, st.mem, 8) == fp as u64,
        fp < 0x100_0000,
        pc < 0x100_0000,
    ensures
        super::run::exec(lay, ret_val(pc), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(js::enc_raw(js::pack_ret(fp, pc))))),
        ),
{
    broadcast use super::blocks::lemma_below_push2;

    let w = fp as u64;
    let p0 = super::calllower::cc_ld(8);
    let tl = seq![
        super::lower::i64c(24),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Shl)),
        super::lower::i64c(super::calllower::ret_low(pc)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Or)),
    ];
    lemma_cc_ld(lay, st, 8);
    super::run::lemma_exec_concat(lay, p0, tl, st);
    let sh = lir::ibin64(lir::IBin::Shl, w, 24);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w)));
    let s2 = st.with_stack(st.stack.push(lir::Val::I64(w)).push(lir::Val::I64(24)));
    let s3 = st.with_stack(st.stack.push(lir::Val::I64(sh)));
    let s4 = st.with_stack(st.stack.push(lir::Val::I64(sh)).push(lir::Val::I64(super::calllower::ret_low(pc))));
    let r1 = tl.skip(1);
    let r2 = r1.skip(1);
    let r3 = r2.skip(1);
    assert(r3 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Or))]);
    assert(r2 =~= seq![super::lower::i64c(super::calllower::ret_low(pc))] + r3);
    assert(r1 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Shl))] + r2);
    assert(r3.skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s2.stack[s2.stack.len() - 2] == lir::Val::I64(w));
    assert(s4.stack[s4.stack.len() - 2] == lir::Val::I64(sh));
    lemma_ret_word(w, pc as u64);
    reveal_with_fuel(super::run::exec, 2);
    assert(super::run::exec(lay, r3, s4) == lir::Outcome::Normal(
        st.with_stack(st.stack.push(lir::Val::I64(js::enc_raw(js::pack_ret(fp, pc))))),
    ));
    assert(super::run::exec(lay, r2, s3) == super::run::exec(lay, r3, s4));
    assert(super::run::exec(lay, r1, s2) == super::run::exec(lay, r2, s3));
    assert(super::run::exec(lay, tl, s1) == super::run::exec(lay, r1, s2));
}

/// What the header's stores may assume.
pub open spec fn header_pre(
    lay: lir::Layout,
    s: js::State,
    tgt: Seq<u64>,
    nb: nat,
    st: lir::St,
    callee: nat,
    this: nat,
    argc: nat,
) -> bool {
    &&& rel(lay, s, st)
    &&& lay.len() >= 5
    &&& 16 <= lay[4].bound
    &&& (lay[0].base + lay[0].bound <= lay[4].base || lay[4].base + lay[4].bound <= lay[0].base)
    &&& ccw(lay, st.mem, 8) == s.fp as u64
    &&& s.fp < 0x100_0000
    &&& s.pc < 0x100_0000
    &&& tgt.len() == s.region.len()
    &&& s.fp + js::hdr_slots() + callee < nb
    &&& s.fp + js::hdr_slots() + this < nb
    &&& nb + js::hdr_slots() <= s.region.len()
    &&& tgt[nb as int] == js::reg(s, callee)
    &&& tgt[(nb + 1) as int] == js::reg(s, this)
    &&& tgt[(nb + 2) as int] == js::enc_argc(argc, js::kind_plain())
    &&& tgt[(nb + 3) as int] == js::enc_raw(js::pack_ret(s.fp, s.pc))
}

/// The run of a list leaves the stack and the locals as they were, and
/// `t` slots of the callee's frame written.
pub open spec fn wrote(lay: lir::Layout, s: js::State, tgt: Seq<u64>, nb: nat, t: nat, st: lir::St, o: lir::Outcome) -> bool {
    match o {
        lir::Outcome::Normal(s2) => s2.stack == st.stack && s2.locals == st.locals && rel(lay, sk(s, tgt, nb, t), s2),
        _ => false,
    }
}

/// A store of the callee's frame keeps the call cache's words.
pub proof fn lemma_stored_cc(lay: lir::Layout, s: js::State, st: lir::St, t: nat, v: u64, off: nat)
    requires
        lay.len() >= 5,
        t < s.region.len(),
        lay[0].bound == 8 * s.region.len(),
        off + 8 <= lay[4].bound,
        lay[0].base + lay[0].bound <= lay[4].base || lay[4].base + lay[4].bound <= lay[0].base,
    ensures
        ccw(lay, stored(lay, st, t, v).mem, off) == ccw(lay, st.mem, off),
{
    lemma_cc_other(lay, st.mem, slot_addr(lay, t as int), v as nat, off);
}

/// [`super::calllower::header_ins`]: the four header slots.
pub proof fn lemma_header(
    lay: lir::Layout,
    s: js::State,
    tgt: Seq<u64>,
    cs: nat,
    st: lir::St,
    callee: nat,
    this: nat,
    argc: nat,
)
    requires
        header_pre(lay, s, tgt, s.fp + cs, st, callee, this, argc),
    ensures
        wrote(lay, s, tgt, s.fp + cs, s.fp + cs + 4, st, super::run::exec(
            lay,
            super::calllower::header_ins(cs, callee, this, argc, s.pc),
            st,
        )),
{
    let nb = s.fp + cs;
    let a = |o: nat| st.stack.push(lir::Val::I64((8 * s.fp + o) as u64));
    lemma_sk_start(s, tgt, nb);
    // The callee.
    let o0 = super::calllower::new_off(cs, js::hdr_callee());
    let v0 = super::lower::load_ins(reg_off(callee));
    let h0 = super::lower::store_ins(o0, v0);
    let sa0 = st.with_stack(a(o0));
    lemma_reg_load(lay, s, tgt, nb, nb, sa0, callee);
    lemma_store_step(lay, s, tgt, nb, nb, st, o0, v0, sa0.with_stack(a(o0).push(lir::Val::I64(tgt[nb as int]))));
    let st1 = stored(lay, st, nb, tgt[nb as int]);
    // `this`.
    let o1 = super::calllower::new_off(cs, js::hdr_this());
    let v1 = super::lower::load_ins(reg_off(this));
    let h1 = super::lower::store_ins(o1, v1);
    let sa1 = st1.with_stack(a(o1));
    lemma_reg_load(lay, s, tgt, nb, nb + 1, sa1, this);
    lemma_store_step(lay, s, tgt, nb, nb + 1, st1, o1, v1, sa1.with_stack(a(o1).push(lir::Val::I64(tgt[(nb + 1) as int]))));
    let st2 = stored(lay, st1, nb + 1, tgt[(nb + 1) as int]);
    super::run::lemma_exec_concat(lay, h0, h1, st);
    // The argument count.
    let o2 = super::calllower::new_off(cs, js::hdr_argc());
    let v2 = seq![super::lower::i64c(js::enc_argc(argc, js::kind_plain()))];
    let h2 = super::lower::store_ins(o2, v2);
    let sa2 = st2.with_stack(a(o2));
    lemma_k(lay, sa2, js::enc_argc(argc, js::kind_plain()));
    lemma_store_step(lay, s, tgt, nb, nb + 2, st2, o2, v2, sa2.with_stack(a(o2).push(lir::Val::I64(tgt[(nb + 2) as int]))));
    let st3 = stored(lay, st2, nb + 2, tgt[(nb + 2) as int]);
    super::run::lemma_exec_concat(lay, h0 + h1, h2, st);
    // The return address.
    let o3 = super::calllower::new_off(cs, js::hdr_ret());
    let v3 = ret_val(s.pc);
    let h3 = super::lower::store_ins(o3, v3);
    lemma_stored_cc(lay, s, st, nb, tgt[nb as int], 8);
    lemma_stored_cc(lay, s, st1, nb + 1, tgt[(nb + 1) as int], 8);
    lemma_stored_cc(lay, s, st2, nb + 2, tgt[(nb + 2) as int], 8);
    let sa3 = st3.with_stack(a(o3));
    lemma_ret_val(lay, sa3, s.fp, s.pc);
    lemma_store_step(lay, s, tgt, nb, nb + 3, st3, o3, v3, sa3.with_stack(a(o3).push(lir::Val::I64(tgt[(nb + 3) as int]))));
    super::run::lemma_exec_concat(lay, h0 + h1 + h2, h3, st);
    assert(super::calllower::header_ins(cs, callee, this, argc, s.pc) == h0 + h1 + h2 + h3);
}

/// [`super::calllower::args_ins`]: the first `j` arguments.
pub proof fn lemma_args(
    lay: lir::Layout,
    s: js::State,
    tgt: Seq<u64>,
    cs: nat,
    st: lir::St,
    args: nat,
    j: nat,
)
    requires
        rel(lay, sk(s, tgt, s.fp + cs, s.fp + cs + 4), st),
        tgt.len() == s.region.len(),
        s.fp + js::hdr_slots() + args + j <= s.fp + cs,
        s.fp + cs + 4 + j <= s.region.len(),
        forall|i: nat| i < j ==> #[trigger] tgt[(s.fp + cs + 4 + i) as int] == js::reg(s, args + i),
    ensures
        wrote(lay, s, tgt, s.fp + cs, s.fp + cs + 4 + j, st, super::run::exec(
            lay,
            super::calllower::args_ins(cs, args, j),
            st,
        )),
    decreases j,
{
    let nb = s.fp + cs;
    if j == 0 {
        assert(super::calllower::args_ins(cs, args, 0) =~= Seq::<lir::Instr>::empty());
    } else {
        let i = (j - 1) as nat;
        lemma_args(lay, s, tgt, cs, st, args, i);
        let p0 = super::calllower::args_ins(cs, args, i);
        let t = nb + 4 + i;
        let off = super::calllower::new_off(cs, js::hdr_slots() + i);
        let v = super::lower::load_ins(reg_off(args + i));
        let h = super::lower::store_ins(off, v);
        assert(super::calllower::args_ins(cs, args, j) == p0 + h);
        super::run::lemma_exec_concat(lay, p0, h, st);
        let st1 = super::run::exec(lay, p0, st)->Normal_0;
        let sa = st1.with_stack(st1.stack.push(lir::Val::I64((8 * s.fp + off) as u64)));
        lemma_reg_load(lay, s, tgt, nb, t, sa, args + i);
        assert(tgt[t as int] == js::reg(s, args + i));
        lemma_store_step(lay, s, tgt, nb, t, st1, off, v, sa.with_stack(sa.stack.push(lir::Val::I64(tgt[t as int]))));
    }
}

/// The argument stores are simple.
pub proof fn lemma_args_simple(cs: nat, args: nat, j: nat)
    ensures
        super::run::all_simple(super::calllower::args_ins(cs, args, j)),
        super::calllower::args_ins(cs, args, j).len() == 10 * j,
    decreases j,
{
    if j > 0 {
        let i = (j - 1) as nat;
        lemma_args_simple(cs, args, i);
        let h = super::lower::store_ins(
            super::calllower::new_off(cs, js::hdr_slots() + i),
            super::lower::load_ins(reg_off(args + i)),
        );
        lemma_store_simple(super::calllower::new_off(cs, js::hdr_slots() + i), super::lower::load_ins(reg_off(args + i)));
        lemma_load_simple(reg_off(args + i));
        super::intops::lemma_simple_concat(super::calllower::args_ins(cs, args, i), h);
    }
}

/// A slot load is simple, and five instructions.
pub proof fn lemma_load_simple(off: nat)
    ensures
        super::run::all_simple(super::lower::load_ins(off)),
        super::lower::load_ins(off).len() == 5,
{
    let l = super::lower::load_ins(off);
    assert forall|i: int| 0 <= i < l.len() implies super::run::is_simple(#[trigger] l[i]) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

/// A slot store of a simple value block is simple, five instructions more
/// than the block.
pub proof fn lemma_store_simple(off: nat, val: Seq<lir::Instr>)
    requires
        super::run::all_simple(val),
    ensures
        super::run::all_simple(super::lower::store_ins(off, val)),
        super::lower::store_ins(off, val).len() == val.len() + 5,
{
    let a = super::lower::addr_ins(off);
    let t = seq![lir::Instr::Store { region: 0, ty: lir::Ty::I64 }];
    assert(super::run::all_simple(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies super::run::is_simple(#[trigger] a[i]) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
    assert(super::run::all_simple(t)) by {
        assert forall|i: int| 0 <= i < t.len() implies super::run::is_simple(#[trigger] t[i]) by {
            assert(i == 0);
        }
    }
    super::intops::lemma_simple_concat(a, val);
    super::intops::lemma_simple_concat(a + val, t);
}

} // verus!
