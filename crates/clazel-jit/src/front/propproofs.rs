//! The proof that the property lowerings ([`super::proplower`]) satisfy
//! [`super::contract::lowers_p`]: [`lemma_lower_prop_refines`].
//!
//! Bottom up: the words of the four regions and what a store in one does to
//! the others ([`lemma_word_other`]); the loads of the object table and the
//! cache table ([`lemma_tbl_ld`], [`lemma_ic_ld`]); the finding of the entry
//! ([`lemma_find`]); the cache-hit flag and what a non-zero flag says
//! ([`lemma_hit`], [`lemma_hit_facts`]); the heap relation after a store in
//! the frame or in a slot ([`lemma_heap_rel_other_store`],
//! [`lemma_heap_rel_slot_store`]); then each op.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

broadcast use {super::blocks::lemma_below_push1, super::blocks::lemma_below_push2, super::blocks::lemma_drop_last_push};

// ============================================================================
// Section: words of the regions
// ============================================================================

/// `n` bytes read back are below `256^n`.
pub proof fn lemma_read_le_bound(m: lir::Mem, a: nat, n: nat)
    ensures
        lir::read_le(m, a, n) < super::lirmem::p256(n),
    decreases n,
{
    if n > 0 {
        lemma_read_le_bound(m, a + 1, (n - 1) as nat);
        let r = lir::read_le(m, a + 1, (n - 1) as nat);
        let b = lir::byte_at(m, a) as nat;
        let p = super::lirmem::p256((n - 1) as nat);
        assert(b + 256 * r < 256 * p) by (nonlinear_arith)
            requires
                b < 256,
                r < p,
        ;
    }
}

/// A word of a region is a `u64`.
pub proof fn lemma_word_u64(lay: lir::Layout, r: lir::RegionId, m: lir::Mem, off: nat)
    ensures
        super::propspec::word(lay, r, m, off) < 0x1_0000_0000_0000_0000,
        (super::propspec::word(lay, r, m, off) as u64) as nat == super::propspec::word(lay, r, m, off),
{
    lemma_read_le_bound(m, lay[r as int].base + off, 8);
    super::lirmem::lemma_p256_8();
}

/// A store of 8 bytes at byte `x` of region `q` leaves the word at byte
/// `off` of another region `r` alone.
pub proof fn lemma_word_other(
    lay: lir::Layout,
    m: lir::Mem,
    q: lir::RegionId,
    x: nat,
    v: nat,
    r: lir::RegionId,
    off: nat,
)
    requires
        super::propspec::regions_apart(lay),
        q < 4,
        r < 4,
        q != r,
        x + 8 <= lay[q as int].bound,
        off + 8 <= lay[r as int].bound,
    ensures
        super::propspec::word(lay, r, lir::write_le(m, lay[q as int].base + x, v, 8), off) == super::propspec::word(lay, r, m, off),
{
    let lq = lay[q as int];
    let lr = lay[r as int];
    assert(lr.base + lr.bound <= lq.base || lq.base + lq.bound <= lr.base);
    super::lirmem::lemma_read_le_other(m, lq.base + x, v, 8, lr.base + off, 8);
}

/// Two 8-byte words of one region at least 8 bytes apart: a store to one
/// leaves the other alone.
pub proof fn lemma_word_same_region(
    lay: lir::Layout,
    m: lir::Mem,
    r: lir::RegionId,
    x: nat,
    v: nat,
    off: nat,
)
    requires
        off + 8 <= x || x + 8 <= off,
    ensures
        super::propspec::word(lay, r, lir::write_le(m, lay[r as int].base + x, v, 8), off) == super::propspec::word(lay, r, m, off),
{
    super::lirmem::lemma_read_le_other(m, lay[r as int].base + x, v, 8, lay[r as int].base + off, 8);
}

/// A store of a `u64` read back.
pub proof fn lemma_word_same(lay: lir::Layout, m: lir::Mem, r: lir::RegionId, x: nat, v: u64)
    ensures
        super::propspec::word(lay, r, lir::write_le(m, lay[r as int].base + x, v as nat, 8), x) == v as nat,
{
    super::lirmem::lemma_p256_8();
    super::lirmem::lemma_read_write_same(m, lay[r as int].base + x, v as nat, 8);
}

// ============================================================================
// Section: loads of the tables
// ============================================================================

/// The bounds check and load of an index on the stack, inside the region.
pub proof fn lemma_check_load(lay: lir::Layout, r: lir::RegionId, st: lir::St, ix: u64, code: nat)
    requires
        r < lay.len(),
        lir::layout_wf(lay),
        ix as nat + 8 <= lay[r as int].bound,
        st.stack.len() >= 1,
        st.stack.last() == lir::Val::I64(ix),
    ensures
        super::run::exec(
            lay,
            seq![
                lir::Instr::BoundsCheck { region: r, size: 8, code: code },
                lir::Instr::Load { region: r, ty: lir::Ty::I64 },
            ],
            st,
        ) == lir::Outcome::Normal(
            st.with_stack(
                lir::below(st.stack, 1).push(lir::Val::I64(super::propspec::word(lay, r, st.mem, ix as nat) as u64)),
            ),
        ),
{
    reveal_with_fuel(super::run::exec, 3);
    let n = st.stack.len();
    assert(st.stack[n - 1] == st.stack.last());
    assert(lir::masked(lay[r as int].bound, ix as nat) == ix as nat);
    let ins = seq![
        lir::Instr::BoundsCheck { region: r, size: 8, code: code },
        lir::Instr::Load { region: r, ty: lir::Ty::I64 },
    ];
    assert(ins.skip(1) =~= seq![lir::Instr::Load { region: r, ty: lir::Ty::I64 }]);
    assert(ins.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
}

/// [`super::proplower::ic_ld`]: push the word at byte `off` of the cache
/// table.
pub proof fn lemma_ic_ld(lay: lir::Layout, st: lir::St, off: nat)
    requires
        lay.len() >= 4,
        lir::layout_wf(lay),
        off + 8 <= lay[super::propspec::ic_region() as int].bound,
    ensures
        super::run::exec(lay, super::proplower::ic_ld(off), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(super::propspec::word(lay, super::propspec::ic_region(), st.mem, off) as u64))),
        ),
{
    let ins = super::proplower::ic_ld(off);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(off as u64)));
    assert(lay[3].base + lay[3].bound <= 0x1_0000_0000_0000_0000);
    assert((off as u64) as nat == off);
    assert(ins.skip(1) =~= seq![
        lir::Instr::BoundsCheck { region: 3, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 3, ty: lir::Ty::I64 },
    ]);
    lemma_check_load(lay, 3, s1, off as u64, super::lower::bounds_code());
    reveal_with_fuel(super::run::exec, 2);
    assert(lir::below(s1.stack, 1) =~= st.stack);
}

/// [`super::proplower::tbl_ld`]: push word `k` of entry `i`, whose offset is
/// in scratch local 2.
pub proof fn lemma_tbl_ld(lay: lir::Layout, st: lir::St, i: nat, k: nat)
    requires
        lay.len() >= 4,
        lir::layout_wf(lay),
        super::propspec::in_table(lay, i),
        k < 4,
        st.locals.len() > 2,
        st.locals[2] == lir::Val::I64(super::propspec::entry_off(i) as u64),
    ensures
        super::run::exec(lay, super::proplower::tbl_ld(k), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I64(super::propspec::ent(lay, st.mem, i, k) as u64))),
        ),
{
    let ins = super::proplower::tbl_ld(k);
    let b1 = lay[1].bound;
    assert(lay[1].base + b1 <= 0x1_0000_0000_0000_0000);
    let e = super::propspec::entry_off(i);
    assert((e as u64) as nat == e);
    assert(((8 * k) as u64) as nat == 8 * k);
    super::frame::lemma_add_small(e as u64, (8 * k) as u64);
    let ix = (e + 8 * k) as u64;
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(e as u64)));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64((8 * k) as u64)));
    let s3 = st.with_stack(st.stack.push(lir::Val::I64(ix)));
    assert(lir::below(s2.stack, 2).push(lir::Val::I64(ix)) =~= s3.stack);
    let tail = seq![
        lir::Instr::BoundsCheck { region: 1, size: 8, code: super::lower::bounds_code() },
        lir::Instr::Load { region: 1, ty: lir::Ty::I64 },
    ];
    let head = seq![
        lir::Instr::LocalGet(2),
        super::lower::i64c((8 * k) as u64),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
    ];
    assert(ins =~= head + tail);
    super::run::lemma_exec_concat(lay, head, tail, st);
    reveal_with_fuel(super::run::exec, 4);
    assert(super::run::exec(lay, head, st) == lir::Outcome::Normal(s3));
    lemma_check_load(lay, 1, s3, ix, super::lower::bounds_code());
    assert(lir::below(s3.stack, 1) =~= st.stack);
}

// ============================================================================
// Section: finding the entry
// ============================================================================

/// `x & 0xFFFF_FFFF` is `x`'s low 32 bits.
pub proof fn lemma_mask(x: u64)
    ensures
        x & 0xFFFF_FFFFu64 == x % 0x1_0000_0000,
        (x & 0xFFFF_FFFFu64) < 0x1_0000_0000,
{
    assert(x & 0xFFFF_FFFFu64 == x % 0x1_0000_0000) by (bit_vector);
}

/// `i64.mul` of two small numbers is their product.
pub proof fn lemma_mul_small(x: u64, y: u64)
    requires
        (x as int) * (y as int) < 0x1_0000_0000_0000_0000,
    ensures
        lir::ibin64(lir::IBin::Mul, x, y) == (x * y) as u64,
        ((x * y) as u64) as int == (x as int) * (y as int),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(lir::pow2(64) == 0x1_0000_0000_0000_0000);
    assert(0 <= (x as int) * (y as int)) by (nonlinear_arith);
    assert(((x as int) * (y as int)) % 0x1_0000_0000_0000_0000int == (x as int) * (y as int)) by (nonlinear_arith)
        requires
            0 <= (x as int) * (y as int) < 0x1_0000_0000_0000_0000int,
    ;
}

/// The arena index [`super::proplower::find_ins`] computes from a value.
pub open spec fn index_of(v: u64) -> nat {
    (v % 0x1_0000_0000) as nat
}

/// The state after [`super::proplower::find_ins`]: the value in local 1, its
/// entry's offset in local 2, the stack empty.
pub open spec fn found(st: lir::St, v: u64) -> lir::St {
    lir::St {
        stack: Seq::<lir::Val>::empty(),
        locals: st.locals.update(1, lir::Val::I64(v)).update(2, lir::Val::I64(super::propspec::entry_off(index_of(v)) as u64)),
        mem: st.mem,
    }
}

/// The arithmetic of [`super::proplower::find_ins`] after the load.
pub open spec fn find_head() -> Seq<lir::Instr> {
    seq![
        lir::Instr::LocalTee(1),
        super::lower::i64c(super::proplower::index_mask()),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(32),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::LocalTee(2),
        super::lower::i64c(24),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
    ]
}

/// [`find_head`] from the value alone on the stack: the value in local 1,
/// the entry offset in local 2, and the offset of the entry's last word on
/// the stack.
pub proof fn lemma_find_head(lay: lir::Layout, s0: lir::St, v: u64)
    requires
        s0.stack == seq![lir::Val::I64(v)],
        s0.locals.len() > 2,
    ensures
        super::run::exec(lay, find_head(), s0) == lir::Outcome::Normal(
            lir::St {
                stack: seq![lir::Val::I64((super::propspec::entry_off(index_of(v)) + 24) as u64)],
                locals: s0.locals.update(1, lir::Val::I64(v)).update(
                    2,
                    lir::Val::I64(super::propspec::entry_off(index_of(v)) as u64),
                ),
                mem: s0.mem,
            },
        ),
        super::propspec::entry_off(index_of(v)) + 24 < 0x1_0000_0000_0000_0000,
{
    lemma_mask(v);
    let x = v & 0xFFFF_FFFFu64;
    let i = index_of(v);
    assert(x as nat == i);
    lemma_mul_small(x, 32);
    let e = (x * 32) as u64;
    assert(e as nat == super::propspec::entry_off(i));
    super::frame::lemma_add_small(e, 24);
    let top = (e + 24) as u64;
    let l1 = s0.locals.update(1, lir::Val::I64(v));
    let l2 = l1.update(2, lir::Val::I64(e));
    let t8 = find_head();
    let s_chk = lir::St { stack: seq![lir::Val::I64(top)], locals: l2, mem: s0.mem };
    let a1 = lir::St { stack: seq![lir::Val::I64(v)], locals: l1, mem: s0.mem };
    assert(s0.stack.last() == lir::Val::I64(v));
    let a2 = a1.with_stack(seq![lir::Val::I64(v), lir::Val::I64(0xFFFF_FFFFu64)]);
    assert(lir::below(a2.stack, 2) =~= Seq::<lir::Val>::empty());
    let a3 = a1.with_stack(seq![lir::Val::I64(x)]);
    assert(seq![lir::Val::I64(v)].push(lir::Val::I64(0xFFFF_FFFFu64)) =~= a2.stack);
    assert(Seq::<lir::Val>::empty().push(lir::Val::I64(x)) =~= a3.stack);
    let a4 = a1.with_stack(seq![lir::Val::I64(x), lir::Val::I64(32)]);
    assert(a3.stack.push(lir::Val::I64(32)) =~= a4.stack);
    assert(lir::below(a4.stack, 2) =~= Seq::<lir::Val>::empty());
    let a5 = a1.with_stack(seq![lir::Val::I64(e)]);
    assert(Seq::<lir::Val>::empty().push(lir::Val::I64(e)) =~= a5.stack);
    let a6 = lir::St { stack: seq![lir::Val::I64(e)], locals: l2, mem: s0.mem };
    assert(a5.stack.last() == lir::Val::I64(e));
    let a7 = a6.with_stack(seq![lir::Val::I64(e), lir::Val::I64(24)]);
    assert(a6.stack.push(lir::Val::I64(24)) =~= a7.stack);
    assert(lir::below(a7.stack, 2) =~= Seq::<lir::Val>::empty());
    assert(Seq::<lir::Val>::empty().push(lir::Val::I64(top)) =~= s_chk.stack);
    let r1 = t8.skip(1);
    let r2 = r1.skip(1);
    let r3 = r2.skip(1);
    let r4 = r3.skip(1);
    let r5 = r4.skip(1);
    let r6 = r5.skip(1);
    let r7 = r6.skip(1);
    assert(r7 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add))]);
    assert(r6 =~= seq![super::lower::i64c(24)] + r7);
    assert(r5 =~= seq![lir::Instr::LocalTee(2)] + r6);
    assert(r4 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul))] + r5);
    assert(r3 =~= seq![super::lower::i64c(32)] + r4);
    assert(r2 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And))] + r3);
    assert(r1 =~= seq![super::lower::i64c(super::proplower::index_mask())] + r2);
    assert(r7.skip(1) =~= Seq::<lir::Instr>::empty());
    assert(super::run::exec(lay, r7.skip(1), s_chk) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r7, a7) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r6, a6) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r5, a5) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r4, a4) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r3, a3) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r2, a2) == lir::Outcome::Normal(s_chk));
    assert(super::run::exec(lay, r1, a1) == lir::Outcome::Normal(s_chk));
}

/// [`super::proplower::find_ins`]: falls through to [`found`] when the entry
/// is in the table, and exits to the handler with no operand from the same
/// state otherwise.
pub proof fn lemma_find(lay: lir::Layout, s: js::State, st: lir::St, obj: nat, h: js::HandlerId)
    requires
        rel(lay, s, st),
        lay.len() >= 4,
        st.stack == Seq::<lir::Val>::empty(),
        js::state_wf(s),
        js::reg_ok(js::cur_code(s), obj),
    ensures
        ({
            let v = js::reg(s, obj);
            let o = super::run::exec(lay, super::proplower::find_ins(obj, h), st);
            &&& super::run::all_simple(super::proplower::find_ins(obj, h))
            &&& super::proplower::find_ins(obj, h).len() == 15
            &&& index_of(v) < 0x1_0000_0000
            &&& super::propspec::in_table(lay, index_of(v)) ==> o == lir::Outcome::Normal(found(st, v))
            &&& !super::propspec::in_table(lay, index_of(v)) ==> o == lir::Outcome::Exit(
                handler_index(h),
                Seq::<lir::Val>::empty(),
                found(st, v),
            )
            &&& rel(lay, s, found(st, v))
        }),
{
    let v = js::reg(s, obj);
    let off = reg_off(obj);
    super::proofs::lemma_reg_slot_ok(s, obj);
    super::frame::lemma_exec_load(lay, s, st, off);
    super::proofs::lemma_blocks_simple(off, 0);
    let ld = super::lower::load_ins(off);
    let tail = seq![
        lir::Instr::LocalTee(1),
        super::lower::i64c(super::proplower::index_mask()),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(32),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::LocalTee(2),
        super::lower::i64c(24),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 1, size: 8, code: handler_index(h) },
        lir::Instr::Drop,
    ];
    let ins = super::proplower::find_ins(obj, h);
    assert(ins == ld + tail);
    assert(ld.len() == 5);
    assert(super::run::all_simple(ins)) by {
        assert forall|k: int| 0 <= k < ins.len() implies super::run::is_simple(#[trigger] ins[k]) by {
            if k < 5 {
                assert(ins[k] == ld[k]);
            } else {
                assert(ins[k] == tail[k - 5]);
            }
        }
    }
    super::run::lemma_exec_concat(lay, ld, tail, st);
    let s0 = st.with_stack(st.stack.push(lir::Val::I64(s.region[(s.fp + off / 8) as int])));
    assert(s.region[(s.fp + off / 8) as int] == v);
    lemma_mask(v);
    let x = v & 0xFFFF_FFFFu64;
    let i = index_of(v);
    assert(x as nat == i);
    lemma_mul_small(x, 32);
    let e = (x * 32) as u64;
    assert(e as nat == super::propspec::entry_off(i));
    super::frame::lemma_add_small(e, 24);
    let l1 = st.locals.update(1, lir::Val::I64(v));
    let l2 = l1.update(2, lir::Val::I64(e));
    let top = (e + 24) as u64;
    let s_chk = lir::St { stack: seq![lir::Val::I64(top)], locals: l2, mem: st.mem };
    reveal_with_fuel(super::run::exec, 3);
    // The first eight instructions of the tail.
    let t8 = tail.take(8);
    let t2 = tail.skip(8);
    assert(tail =~= t8 + t2);
    super::run::lemma_exec_concat(lay, t8, t2, s0);
    assert(s0.stack =~= seq![lir::Val::I64(v)]);
    assert(t8 =~= find_head());
    lemma_find_head(lay, s0, v);
    let f = found(st, v);
    assert(f.locals == l2);
    assert(t2[0] == lir::Instr::BoundsCheck { region: 1, size: 8, code: handler_index(h) });
    assert(t2[1] == lir::Instr::Drop);
    assert(t2.skip(1)[0] == lir::Instr::Drop);
    assert(t2.skip(1).skip(1).len() == 0);
    assert(lir::below(s_chk.stack, 1) =~= Seq::<lir::Val>::empty());
    assert(s_chk.with_stack(Seq::<lir::Val>::empty()) == f);
    assert(s_chk.stack.drop_last() =~= Seq::<lir::Val>::empty());
    assert(locals_rel(s, f.locals));
}

// ============================================================================
// Section: the cache-hit flag
// ============================================================================

/// `i32.and`.
pub open spec fn andf(x: u32, y: u32) -> u32 {
    lir::ibin32(lir::IBin::And, x, y)
}

/// A non-zero `and` has non-zero operands.
pub proof fn lemma_andf(x: u32, y: u32)
    ensures
        andf(x, y) != 0 ==> x != 0 && y != 0,
{
    assert((x & y) != 0 ==> x != 0 && y != 0) by (bit_vector);
}

/// Entry word `k` as the `u64` LIR loads.
pub open spec fn ew(lay: lir::Layout, m: lir::Mem, i: nat, k: nat) -> u64 {
    super::propspec::ent(lay, m, i, k) as u64
}

/// Cache-table word at byte `off` as the `u64` LIR loads.
pub open spec fn cw(lay: lir::Layout, m: lir::Mem, off: nat) -> u64 {
    super::propspec::word(lay, super::propspec::ic_region(), m, off) as u64
}

/// The flag of [`super::proplower::ref_test`].
pub open spec fn f_ref(lay: lir::Layout, m: lir::Mem, i: nat, v: u64) -> u32 {
    lir::bool_i32(lir::icmp(lir::ICmp::Eq, 64, ew(lay, m, i, 0) as int, v as int))
}

/// The flag after [`super::proplower::nonempty_test`].
pub open spec fn f_nonempty(lay: lir::Layout, m: lir::Mem, ic: nat, f: u32) -> u32 {
    andf(f, lir::bool_i32(lir::icmp(lir::ICmp::Ne, 64, cw(lay, m, 16 * ic) as int, 0)))
}

/// The flag after [`super::proplower::shape_test`].
pub open spec fn f_shape(lay: lir::Layout, m: lir::Mem, i: nat, ic: nat, f: u32) -> u32 {
    andf(
        f,
        lir::bool_i32(
            lir::icmp(
                lir::ICmp::Eq,
                64,
                (ew(lay, m, i, 1) & super::proplower::index_mask()) as int,
                cw(lay, m, 16 * ic) as int,
            ),
        ),
    )
}

/// The flag after [`super::proplower::slot_test`].
pub open spec fn f_slot(lay: lir::Layout, m: lir::Mem, i: nat, ic: nat, f: u32) -> u32 {
    andf(
        f,
        lir::bool_i32(lir::icmp(lir::ICmp::LtU, 64, cw(lay, m, 16 * ic + 8) as int, ew(lay, m, i, 3) as int)),
    )
}

/// The flag after [`super::proplower::plain_test`].
pub open spec fn f_plain(lay: lir::Layout, m: lir::Mem, i: nat, f: u32) -> u32 {
    andf(f, lir::bool_i32(lir::ibin64(lir::IBin::ShrU, ew(lay, m, i, 1), 32) == 0))
}

/// The cache-hit flag of [`super::proplower::hit_ins`].
pub open spec fn hit_flag(lay: lir::Layout, m: lir::Mem, i: nat, ic: nat, v: u64, set: bool) -> u32 {
    let g = f_slot(lay, m, i, ic, f_shape(lay, m, i, ic, f_nonempty(lay, m, ic, f_ref(lay, m, i, v))));
    if set {
        f_plain(lay, m, i, g)
    } else {
        g
    }
}

/// What the tests may assume of the state: entry `i` in the table with its
/// offset in local 2, `v` in local 1, the cache entry `ic` in the table.
pub open spec fn hit_pre(lay: lir::Layout, st: lir::St, i: nat, ic: nat, v: u64) -> bool {
    &&& lay.len() >= 4
    &&& lir::layout_wf(lay)
    &&& super::propspec::in_table(lay, i)
    &&& 16 * ic + 16 <= lay[super::propspec::ic_region() as int].bound
    &&& st.locals.len() > 2
    &&& st.locals[1] == lir::Val::I64(v)
    &&& st.locals[2] == lir::Val::I64(super::propspec::entry_off(i) as u64)
}

/// [`super::proplower::ref_test`] pushes [`f_ref`].
pub proof fn lemma_ref_test(lay: lir::Layout, st: lir::St, i: nat, ic: nat, v: u64)
    requires
        hit_pre(lay, st, i, ic, v),
    ensures
        super::run::exec(lay, super::proplower::ref_test(), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(f_ref(lay, st.mem, i, v)))),
        ),
{
    let tl = seq![lir::Instr::LocalGet(1), super::lower::cmp64(lir::ICmp::Eq)];
    lemma_tbl_ld(lay, st, i, 0);
    super::run::lemma_exec_concat(lay, super::proplower::tbl_ld(0), tl, st);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(ew(lay, st.mem, i, 0))));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(v)));
    reveal_with_fuel(super::run::exec, 3);
    assert(tl.skip(1) =~= seq![super::lower::cmp64(lir::ICmp::Eq)]);
    assert(tl.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s2.stack[s2.stack.len() - 2] == lir::Val::I64(ew(lay, st.mem, i, 0)));
}

/// [`super::proplower::nonempty_test`] gives [`f_nonempty`].
pub proof fn lemma_nonempty_test(
    lay: lir::Layout,
    st: lir::St,
    i: nat,
    ic: nat,
    v: u64,
    f: u32,
    base: Seq<lir::Val>,
)
    requires
        hit_pre(lay, st, i, ic, v),
        st.stack == base.push(lir::Val::I32(f)),
    ensures
        super::run::exec(lay, super::proplower::nonempty_test(ic), st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I32(f_nonempty(lay, st.mem, ic, f)))),
        ),
{
    let tl = seq![super::lower::i64c(0), super::lower::cmp64(lir::ICmp::Ne), super::proplower::and32()];
    lemma_ic_ld(lay, st, 16 * ic);
    super::run::lemma_exec_concat(lay, super::proplower::ic_ld(16 * ic), tl, st);
    let w = cw(lay, st.mem, 16 * ic);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w)));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(0)));
    let c = lir::bool_i32(lir::icmp(lir::ICmp::Ne, 64, w as int, 0));
    let s3 = st.with_stack(st.stack.push(lir::Val::I32(c)));
    reveal_with_fuel(super::run::exec, 4);
    assert(tl.skip(1) =~= seq![super::lower::cmp64(lir::ICmp::Ne), super::proplower::and32()]);
    assert(tl.skip(1).skip(1) =~= seq![super::proplower::and32()]);
    assert(tl.skip(1).skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s2.stack[s2.stack.len() - 2] == lir::Val::I64(w));
    assert(s3.stack[s3.stack.len() - 2] == lir::Val::I32(f));
}

/// [`super::proplower::shape_test`] gives [`f_shape`].
pub proof fn lemma_shape_test(
    lay: lir::Layout,
    st: lir::St,
    i: nat,
    ic: nat,
    v: u64,
    f: u32,
    base: Seq<lir::Val>,
)
    requires
        hit_pre(lay, st, i, ic, v),
        st.stack == base.push(lir::Val::I32(f)),
    ensures
        super::run::exec(lay, super::proplower::shape_test(ic), st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I32(f_shape(lay, st.mem, i, ic, f)))),
        ),
{
    let p1 = super::proplower::tbl_ld(1);
    let p2 = seq![
        super::lower::i64c(super::proplower::index_mask()),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
    ];
    let p3 = super::proplower::ic_ld(16 * ic);
    let p4 = seq![super::lower::cmp64(lir::ICmp::Eq), super::proplower::and32()];
    assert(super::proplower::shape_test(ic) == p1 + p2 + p3 + p4);
    super::run::lemma_exec_concat(lay, p1 + p2 + p3, p4, st);
    super::run::lemma_exec_concat(lay, p1 + p2, p3, st);
    super::run::lemma_exec_concat(lay, p1, p2, st);
    let w1 = ew(lay, st.mem, i, 1);
    let ms = w1 & super::proplower::index_mask();
    lemma_tbl_ld(lay, st, i, 1);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w1)));
    let s1b = s1.with_stack(s1.stack.push(lir::Val::I64(super::proplower::index_mask())));
    let s2 = st.with_stack(st.stack.push(lir::Val::I64(ms)));
    assert(super::run::exec(lay, p2, s1) == lir::Outcome::Normal(s2)) by {
        reveal_with_fuel(super::run::exec, 3);
        assert(p2.skip(1) =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And))]);
        assert(p2.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
        assert(s1b.stack[s1b.stack.len() - 2] == lir::Val::I64(w1));
    }
    lemma_ic_ld(lay, s2, 16 * ic);
    let w = cw(lay, st.mem, 16 * ic);
    let s3 = s2.with_stack(s2.stack.push(lir::Val::I64(w)));
    let c = lir::bool_i32(lir::icmp(lir::ICmp::Eq, 64, ms as int, w as int));
    let s4 = st.with_stack(st.stack.push(lir::Val::I32(c)));
    reveal_with_fuel(super::run::exec, 3);
    assert(p4.skip(1) =~= seq![super::proplower::and32()]);
    assert(p4.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s3.stack[s3.stack.len() - 2] == lir::Val::I64(ms));
    assert(s4.stack[s4.stack.len() - 2] == lir::Val::I32(f));
}

/// [`super::proplower::slot_test`] gives [`f_slot`].
pub proof fn lemma_slot_test(
    lay: lir::Layout,
    st: lir::St,
    i: nat,
    ic: nat,
    v: u64,
    f: u32,
    base: Seq<lir::Val>,
)
    requires
        hit_pre(lay, st, i, ic, v),
        st.stack == base.push(lir::Val::I32(f)),
    ensures
        super::run::exec(lay, super::proplower::slot_test(ic), st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I32(f_slot(lay, st.mem, i, ic, f)))),
        ),
{
    let p1 = super::proplower::ic_ld(16 * ic + 8);
    let p2 = super::proplower::tbl_ld(3);
    let p3 = seq![super::lower::cmp64(lir::ICmp::LtU), super::proplower::and32()];
    assert(super::proplower::slot_test(ic) == p1 + p2 + p3);
    super::run::lemma_exec_concat(lay, p1 + p2, p3, st);
    super::run::lemma_exec_concat(lay, p1, p2, st);
    lemma_ic_ld(lay, st, 16 * ic + 8);
    let w = cw(lay, st.mem, 16 * ic + 8);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w)));
    lemma_tbl_ld(lay, s1, i, 3);
    let w3 = ew(lay, st.mem, i, 3);
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(w3)));
    let c = lir::bool_i32(lir::icmp(lir::ICmp::LtU, 64, w as int, w3 as int));
    let s3 = st.with_stack(st.stack.push(lir::Val::I32(c)));
    reveal_with_fuel(super::run::exec, 3);
    assert(p3.skip(1) =~= seq![super::proplower::and32()]);
    assert(p3.skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s2.stack[s2.stack.len() - 2] == lir::Val::I64(w));
    assert(s3.stack[s3.stack.len() - 2] == lir::Val::I32(f));
}

/// [`super::proplower::plain_test`] gives [`f_plain`].
pub proof fn lemma_plain_test(
    lay: lir::Layout,
    st: lir::St,
    i: nat,
    ic: nat,
    v: u64,
    f: u32,
    base: Seq<lir::Val>,
)
    requires
        hit_pre(lay, st, i, ic, v),
        st.stack == base.push(lir::Val::I32(f)),
    ensures
        super::run::exec(lay, super::proplower::plain_test(), st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I32(f_plain(lay, st.mem, i, f)))),
        ),
{
    let p1 = super::proplower::tbl_ld(1);
    let p2 = seq![
        super::lower::i64c(32),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::ShrU)),
        lir::Instr::Un(lir::UnOp::I64Eqz),
        super::proplower::and32(),
    ];
    assert(super::proplower::plain_test() == p1 + p2);
    super::run::lemma_exec_concat(lay, p1, p2, st);
    lemma_tbl_ld(lay, st, i, 1);
    let w1 = ew(lay, st.mem, i, 1);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w1)));
    let s1b = s1.with_stack(s1.stack.push(lir::Val::I64(32)));
    let sh = lir::ibin64(lir::IBin::ShrU, w1, 32);
    let s2 = st.with_stack(st.stack.push(lir::Val::I64(sh)));
    let c = lir::bool_i32(sh == 0);
    let s3 = st.with_stack(st.stack.push(lir::Val::I32(c)));
    reveal_with_fuel(super::run::exec, 5);
    assert(p2.skip(1) =~= seq![
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::ShrU)),
        lir::Instr::Un(lir::UnOp::I64Eqz),
        super::proplower::and32(),
    ]);
    assert(p2.skip(1).skip(1) =~= seq![lir::Instr::Un(lir::UnOp::I64Eqz), super::proplower::and32()]);
    assert(p2.skip(1).skip(1).skip(1) =~= seq![super::proplower::and32()]);
    assert(p2.skip(1).skip(1).skip(1).skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s1b.stack[s1b.stack.len() - 2] == lir::Val::I64(w1));
    assert(lir::below(s2.stack, 1).push(lir::Val::I32(c)) =~= s3.stack);
    assert(s3.stack[s3.stack.len() - 2] == lir::Val::I32(f));
}

/// [`super::proplower::hit_ins`] from the found state leaves [`hit_flag`]
/// alone on the stack.
pub proof fn lemma_hit(lay: lir::Layout, st: lir::St, i: nat, ic: nat, v: u64, set: bool)
    requires
        hit_pre(lay, st, i, ic, v),
        st.stack == Seq::<lir::Val>::empty(),
    ensures
        super::run::exec(lay, super::proplower::hit_ins(ic, set), st) == lir::Outcome::Normal(
            st.with_stack(seq![lir::Val::I32(hit_flag(lay, st.mem, i, ic, v, set))]),
        ),
        super::run::all_simple(super::proplower::hit_ins(ic, set)),
        super::proplower::hit_ins(ic, set).len() <= 44,
{
    let m = st.mem;
    let e = Seq::<lir::Val>::empty();
    let a = super::proplower::ref_test();
    let b = super::proplower::nonempty_test(ic);
    let c = super::proplower::shape_test(ic);
    let d = super::proplower::slot_test(ic);
    let f0 = f_ref(lay, m, i, v);
    let f1 = f_nonempty(lay, m, ic, f0);
    let f2 = f_shape(lay, m, i, ic, f1);
    let f3 = f_slot(lay, m, i, ic, f2);
    let s0 = st.with_stack(seq![lir::Val::I32(f0)]);
    let s1 = st.with_stack(seq![lir::Val::I32(f1)]);
    let s2 = st.with_stack(seq![lir::Val::I32(f2)]);
    let s3 = st.with_stack(seq![lir::Val::I32(f3)]);
    assert(e.push(lir::Val::I32(f0)) =~= seq![lir::Val::I32(f0)]);
    assert(e.push(lir::Val::I32(f1)) =~= seq![lir::Val::I32(f1)]);
    assert(e.push(lir::Val::I32(f2)) =~= seq![lir::Val::I32(f2)]);
    assert(e.push(lir::Val::I32(f3)) =~= seq![lir::Val::I32(f3)]);
    lemma_ref_test(lay, st, i, ic, v);
    lemma_nonempty_test(lay, s0, i, ic, v, f0, e);
    lemma_shape_test(lay, s1, i, ic, v, f1, e);
    lemma_slot_test(lay, s2, i, ic, v, f2, e);
    super::run::lemma_exec_concat(lay, a, b, st);
    super::run::lemma_exec_concat(lay, a + b, c, st);
    super::run::lemma_exec_concat(lay, a + b + c, d, st);
    let common = a + b + c + d;
    assert(super::run::exec(lay, common, st) == lir::Outcome::Normal(s3));
    if set {
        lemma_plain_test(lay, s3, i, ic, v, f3, e);
        super::run::lemma_exec_concat(lay, common, super::proplower::plain_test(), st);
        assert(e.push(lir::Val::I32(f_plain(lay, m, i, f3))) =~= seq![lir::Val::I32(f_plain(lay, m, i, f3))]);
    }
    lemma_hit_simple(ic, set);
}

/// [`super::proplower::hit_ins`] is simple instructions, at most 44.
pub proof fn lemma_hit_simple(ic: nat, set: bool)
    ensures
        super::run::all_simple(super::proplower::hit_ins(ic, set)),
        super::proplower::hit_ins(ic, set).len() <= 44,
{
    let ins = super::proplower::hit_ins(ic, set);
    assert(super::run::all_simple(ins)) by {
        assert forall|k: int| 0 <= k < ins.len() implies super::run::is_simple(#[trigger] ins[k]) by {
            assert(super::run::is_simple(ins[k]));
        }
    }
}

/// What a non-zero hit flag says, in the words of the regions.
pub proof fn lemma_hit_facts(lay: lir::Layout, m: lir::Mem, i: nat, ic: nat, v: u64, set: bool)
    requires
        hit_flag(lay, m, i, ic, v, set) != 0,
    ensures
        super::propspec::ent(lay, m, i, 0) == v as nat,
        super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic) != 0,
        super::propspec::shape_bits(super::propspec::ent(lay, m, i, 1)) == super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic),
        super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic + 8) < super::propspec::ent(lay, m, i, 3),
{
    let f0 = f_ref(lay, m, i, v);
    let f1 = f_nonempty(lay, m, ic, f0);
    let f2 = f_shape(lay, m, i, ic, f1);
    let f3 = f_slot(lay, m, i, ic, f2);
    if set {
        lemma_andf(f3, lir::bool_i32(lir::ibin64(lir::IBin::ShrU, ew(lay, m, i, 1), 32) == 0));
    }
    assert(f3 != 0);
    lemma_andf(f2, lir::bool_i32(lir::icmp(lir::ICmp::LtU, 64, cw(lay, m, 16 * ic + 8) as int, ew(lay, m, i, 3) as int)));
    lemma_andf(f1, lir::bool_i32(
        lir::icmp(
            lir::ICmp::Eq,
            64,
            (ew(lay, m, i, 1) & super::proplower::index_mask()) as int,
            cw(lay, m, 16 * ic) as int,
        ),
    ));
    lemma_andf(f0, lir::bool_i32(lir::icmp(lir::ICmp::Ne, 64, cw(lay, m, 16 * ic) as int, 0)));
    lemma_word_u64(lay, super::propspec::obj_region(), m, super::propspec::entry_off(i));
    lemma_word_u64(lay, super::propspec::obj_region(), m, super::propspec::entry_off(i) + 8);
    lemma_word_u64(lay, super::propspec::obj_region(), m, super::propspec::entry_off(i) + 24);
    lemma_word_u64(lay, super::propspec::ic_region(), m, 16 * ic);
    lemma_word_u64(lay, super::propspec::ic_region(), m, 16 * ic + 8);
    lemma_mask(ew(lay, m, i, 1));
}

// ============================================================================
// Section: the heap relation after a store
// ============================================================================

/// The words of entry `k` are unchanged by a store outside region 1.
pub proof fn lemma_ent_other(lay: lir::Layout, m: lir::Mem, q: lir::RegionId, x: nat, val: nat, k: nat)
    requires
        super::propspec::regions_apart(lay),
        q < 4,
        q != super::propspec::obj_region(),
        x + 8 <= lay[q as int].bound,
        super::propspec::in_table(lay, k),
    ensures
        forall|w: nat|
            #![trigger super::propspec::ent(lay, lir::write_le(m, lay[q as int].base + x, val, 8), k, w)]
            w < 4 ==> super::propspec::ent(lay, lir::write_le(m, lay[q as int].base + x, val, 8), k, w) == super::propspec::ent(lay, m, k, w),
{
    assert forall|w: nat| w < 4 implies #[trigger] super::propspec::ent(lay, lir::write_le(m, lay[q as int].base + x, val, 8), k, w)
        == super::propspec::ent(lay, m, k, w) by {
        lemma_word_other(lay, m, q, x, val, super::propspec::obj_region(), super::propspec::entry_off(k) + 8 * w);
    }
}

/// A store in region 0 or 3 keeps the heap relation.
pub proof fn lemma_heap_rel_other_store(
    lay: lir::Layout,
    h: js::Heap,
    m: lir::Mem,
    q: lir::RegionId,
    x: nat,
    val: nat,
)
    requires
        super::propspec::regions_apart(lay),
        q == 0 || q == 3,
        x + 8 <= lay[q as int].bound,
        super::propspec::heap_rel(lay, h, m),
    ensures
        super::propspec::heap_rel(lay, h, lir::write_le(m, lay[q as int].base + x, val, 8)),
{
    let m2 = lir::write_le(m, lay[q as int].base + x, val, 8);
    assert forall|k: nat| #[trigger] super::propspec::in_table(lay, k) implies super::propspec::entry_rel(lay, h, m2, k) by {
        lemma_ent_other(lay, m, q, x, val, k);
        assert(super::propspec::entry_rel(lay, h, m, k));
        assert(super::propspec::ent(lay, m2, k, 0) == super::propspec::ent(lay, m, k, 0));
        assert(super::propspec::ent(lay, m2, k, 1) == super::propspec::ent(lay, m, k, 1));
        assert(super::propspec::ent(lay, m2, k, 2) == super::propspec::ent(lay, m, k, 2));
        assert(super::propspec::ent(lay, m2, k, 3) == super::propspec::ent(lay, m, k, 3));
        let w2 = super::propspec::ent(lay, m, k, 2);
        let w3 = super::propspec::ent(lay, m, k, 3);
        if super::propspec::shape_bits(super::propspec::ent(lay, m, k, 1)) != 0 {
            let c = h.cells[k as u32];
            assert forall|j: int| 0 <= j < w3 implies super::propspec::word(lay, super::propspec::slot_region(), m2, (w2 + 8 * j) as nat)
                == #[trigger] c.slots[j] as nat by {
                assert(super::propspec::word(lay, super::propspec::slot_region(), m, (w2 + 8 * j) as nat) == c.slots[j] as nat);
                assert(w2 + 8 * j + 8 <= w2 + 8 * w3) by (nonlinear_arith)
                    requires
                        0 <= j < w3,
                ;
                lemma_word_other(lay, m, q, x, val, super::propspec::slot_region(), (w2 + 8 * j) as nat);
            }
        }
    }
    assert forall|i: nat, k: nat|
        #![trigger super::propspec::described(lay, m2, i), super::propspec::described(lay, m2, k)]
        super::propspec::described(lay, m2, i) && super::propspec::described(lay, m2, k) && i != k implies super::propspec::ent(lay, m2, i, 2) + 8 * super::propspec::ent(lay, m2, i, 3)
        <= super::propspec::ent(lay, m2, k, 2) || super::propspec::ent(lay, m2, k, 2) + 8 * super::propspec::ent(lay, m2, k, 3) <= super::propspec::ent(lay, m2, i, 2) by {
        lemma_ent_other(lay, m, q, x, val, i);
        lemma_ent_other(lay, m, q, x, val, k);
        assert(super::propspec::ent(lay, m2, i, 1) == super::propspec::ent(lay, m, i, 1));
        assert(super::propspec::ent(lay, m2, k, 1) == super::propspec::ent(lay, m, k, 1));
        assert(super::propspec::ent(lay, m2, i, 2) == super::propspec::ent(lay, m, i, 2));
        assert(super::propspec::ent(lay, m2, k, 2) == super::propspec::ent(lay, m, k, 2));
        assert(super::propspec::ent(lay, m2, i, 3) == super::propspec::ent(lay, m, i, 3));
        assert(super::propspec::ent(lay, m2, k, 3) == super::propspec::ent(lay, m, k, 3));
        assert(super::propspec::described(lay, m, i) && super::propspec::described(lay, m, k));
    }
}

/// A store in region 0 keeps the cache-table relation.
pub proof fn lemma_ic_rel_frame_store(lay: lir::Layout, ics: Seq<js::IcEntry>, m: lir::Mem, q: lir::RegionId, x: nat, val: nat)
    requires
        super::propspec::regions_apart(lay),
        q < 3,
        x + 8 <= lay[q as int].bound,
        super::propspec::ic_rel(lay, ics, m),
    ensures
        super::propspec::ic_rel(lay, ics, lir::write_le(m, lay[q as int].base + x, val, 8)),
{
    assert forall|k: int| 0 <= k < ics.len() implies super::propspec::word(
        lay,
        super::propspec::ic_region(),
        lir::write_le(m, lay[q as int].base + x, val, 8),
        (16 * k) as nat,
    ) == (#[trigger] ics[k]).shape && super::propspec::word(
        lay,
        super::propspec::ic_region(),
        lir::write_le(m, lay[q as int].base + x, val, 8),
        (16 * k + 8) as nat,
    ) == ics[k].slot by {
        lemma_word_other(lay, m, q, x, val, super::propspec::ic_region(), (16 * k) as nat);
        lemma_word_other(lay, m, q, x, val, super::propspec::ic_region(), (16 * k + 8) as nat);
    }
}

/// The cell at index `i` with slot `sl` set to `x`.
pub open spec fn set_slot(h: js::Heap, i: nat, sl: nat, x: u64) -> js::Heap {
    let c = h.cells[i as u32];
    js::Heap { cells: h.cells.insert(i as u32, js::Cell { slots: c.slots.update(sl as int, x), ..c }) }
}

/// The byte offset in region 2 of slot `sl` of entry `i`.
pub open spec fn slot_off(lay: lir::Layout, m: lir::Mem, i: nat, sl: nat) -> nat {
    super::propspec::ent(lay, m, i, 2) + 8 * sl
}

/// A store of `x` in slot `sl` of the described entry `i` keeps the heap
/// relation, for the heap with that slot set.
pub proof fn lemma_heap_rel_slot_store(lay: lir::Layout, h: js::Heap, m: lir::Mem, i: nat, sl: nat, x: u64)
    requires
        super::propspec::regions_apart(lay),
        super::propspec::heap_rel(lay, h, m),
        super::propspec::described(lay, m, i),
        sl < super::propspec::ent(lay, m, i, 3),
    ensures
        slot_off(lay, m, i, sl) + 8 <= lay[super::propspec::slot_region() as int].bound,
        super::propspec::heap_rel(
            lay,
            set_slot(h, i, sl, x),
            lir::write_le(m, lay[super::propspec::slot_region() as int].base + slot_off(lay, m, i, sl), x as nat, 8),
        ),
{
    let a = slot_off(lay, m, i, sl);
    let m2 = lir::write_le(m, lay[2].base + a, x as nat, 8);
    let h2 = set_slot(h, i, sl, x);
    assert(super::propspec::entry_rel(lay, h, m, i));
    let w2i = super::propspec::ent(lay, m, i, 2);
    let w3i = super::propspec::ent(lay, m, i, 3);
    assert(a + 8 <= w2i + 8 * w3i) by (nonlinear_arith)
        requires
            a == w2i + 8 * sl,
            sl < w3i,
    ;
    assert(a + 8 <= lay[2].bound);
    assert forall|k: nat| #[trigger] super::propspec::in_table(lay, k) implies super::propspec::entry_rel(lay, h2, m2, k) by {
        lemma_ent_other(lay, m, super::propspec::slot_region(), a, x as nat, k);
        assert(super::propspec::entry_rel(lay, h, m, k));
        assert(super::propspec::ent(lay, m2, k, 0) == super::propspec::ent(lay, m, k, 0));
        assert(super::propspec::ent(lay, m2, k, 1) == super::propspec::ent(lay, m, k, 1));
        assert(super::propspec::ent(lay, m2, k, 2) == super::propspec::ent(lay, m, k, 2));
        assert(super::propspec::ent(lay, m2, k, 3) == super::propspec::ent(lay, m, k, 3));
        let w2 = super::propspec::ent(lay, m, k, 2);
        let w3 = super::propspec::ent(lay, m, k, 3);
        if super::propspec::shape_bits(super::propspec::ent(lay, m, k, 1)) != 0 {
            let c = h.cells[k as u32];
            if k == i {
                let c2 = h2.cells[k as u32];
                assert(c2.slots == c.slots.update(sl as int, x));
                assert forall|j: int| 0 <= j < w3 implies super::propspec::word(lay, super::propspec::slot_region(), m2, (w2 + 8 * j) as nat)
                    == #[trigger] c2.slots[j] as nat by {
                    if j == sl {
                        lemma_word_same(lay, m, super::propspec::slot_region(), a, x);
                    } else {
                        assert(super::propspec::word(lay, super::propspec::slot_region(), m, (w2 + 8 * j) as nat) == c.slots[j] as nat);
                        assert((w2 + 8 * j) + 8 <= a || a + 8 <= w2 + 8 * j) by (nonlinear_arith)
                            requires
                                a == w2 + 8 * sl,
                                j != sl,
                                0 <= j,
                        ;
                        lemma_word_same_region(lay, m, super::propspec::slot_region(), a, x as nat, (w2 + 8 * j) as nat);
                    }
                }
            } else {
                assert(super::propspec::described(lay, m, k));
                assert((k as u32) != (i as u32));
                assert(h2.cells[k as u32] == c);
                assert(w2i + 8 * w3i <= w2 || w2 + 8 * w3 <= w2i);
                assert forall|j: int| 0 <= j < w3 implies super::propspec::word(lay, super::propspec::slot_region(), m2, (w2 + 8 * j) as nat)
                    == #[trigger] c.slots[j] as nat by {
                    assert(super::propspec::word(lay, super::propspec::slot_region(), m, (w2 + 8 * j) as nat) == c.slots[j] as nat);
                    assert(w2 + 8 * j + 8 <= w2 + 8 * w3) by (nonlinear_arith)
                        requires
                            0 <= j < w3,
                    ;
                    assert(w2i <= a);
                    lemma_word_same_region(lay, m, super::propspec::slot_region(), a, x as nat, (w2 + 8 * j) as nat);
                }
            }
        }
    }
    assert forall|p: nat, k: nat|
        #![trigger super::propspec::described(lay, m2, p), super::propspec::described(lay, m2, k)]
        super::propspec::described(lay, m2, p) && super::propspec::described(lay, m2, k) && p != k implies super::propspec::ent(lay, m2, p, 2) + 8 * super::propspec::ent(lay, m2, p, 3)
        <= super::propspec::ent(lay, m2, k, 2) || super::propspec::ent(lay, m2, k, 2) + 8 * super::propspec::ent(lay, m2, k, 3) <= super::propspec::ent(lay, m2, p, 2) by {
        lemma_ent_other(lay, m, super::propspec::slot_region(), a, x as nat, p);
        lemma_ent_other(lay, m, super::propspec::slot_region(), a, x as nat, k);
        assert(super::propspec::ent(lay, m2, p, 1) == super::propspec::ent(lay, m, p, 1));
        assert(super::propspec::ent(lay, m2, k, 1) == super::propspec::ent(lay, m, k, 1));
        assert(super::propspec::ent(lay, m2, p, 2) == super::propspec::ent(lay, m, p, 2));
        assert(super::propspec::ent(lay, m2, k, 2) == super::propspec::ent(lay, m, k, 2));
        assert(super::propspec::ent(lay, m2, p, 3) == super::propspec::ent(lay, m, p, 3));
        assert(super::propspec::ent(lay, m2, k, 3) == super::propspec::ent(lay, m, k, 3));
        assert(super::propspec::described(lay, m, p) && super::propspec::described(lay, m, k));
    }
}

// ============================================================================
// Section: the guard and the slot address
// ============================================================================

/// The exit to handler `h`, exactly: the operand `pc`, the state as it was.
pub proof fn lemma_exit_exact(lay: lir::Layout, h: js::HandlerId, pc: nat, st: lir::St, fuel: nat)
    requires
        fuel > 2,
    ensures
        lir::eval(lay, super::run::chain(super::lower::exit_ins(h, pc)), st, fuel) == lir::Outcome::Exit(
            handler_index(h),
            seq![lir::Val::I32(pc as u32)],
            st,
        ),
{
    let ins = super::lower::exit_ins(h, pc);
    assert(super::run::all_simple(ins)) by {
        assert forall|i: int| 0 <= i < ins.len() implies super::run::is_simple(#[trigger] ins[i]) by {
            assert(i == 0 || i == 1);
        }
    }
    super::run::lemma_chain(lay, ins, st, fuel);
    reveal_with_fuel(super::run::exec, 3);
    let st1 = st.with_stack(st.stack.push(lir::Val::I32(pc as u32)));
    assert(lir::top(st1.stack, 1) =~= seq![lir::Val::I32(pc as u32)]);
    assert(lir::below(st1.stack, 1) =~= st.stack);
    assert(st1.with_stack(lir::below(st1.stack, 1)) == st);
}

/// [`super::blocks::guarded`] with a zero flag, over [`super::propspec::rel_p`]: the exit to
/// the handler with `pc`, from the state the prefix left.
pub proof fn lemma_guarded_miss(
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    st2: lir::St,
    p: Seq<lir::Instr>,
    rest: lir::Instr,
    fuel: nat,
)
    requires
        super::propspec::rel_p(lay, s, st2.with_stack(Seq::<lir::Val>::empty())),
        s.pc == pc,
        handler_complete(s, op),
        super::run::all_simple(p),
        fuel > p.len() + 8,
        super::run::exec(lay, p, st) == lir::Outcome::Normal(st2),
        st2.stack == seq![lir::Val::I32(0)],
    ensures
        super::propspec::outcome_refines_p(lay, s, op, lbl, lir::eval(lay, super::blocks::guarded(p, op, pc, rest), st, fuel)),
{
    super::run::lemma_chain(lay, p, st, (fuel - 1) as nat);
    let exit = super::run::chain(super::lower::exit_ins(js::op_handler(op), pc));
    let st3 = st2.with_stack(Seq::<lir::Val>::empty());
    reveal_with_fuel(lir::eval, 3);
    super::intops::lemma_if0(lay, lir::Instr::Nop, exit, st2, 0, (fuel - 2) as nat);
    lemma_exit_exact(lay, js::op_handler(op), pc, st3, (fuel - 4) as nat);
}

/// The guard's exit when the prefix itself exits: that exit.
pub proof fn lemma_guarded_prefix_exit(
    op: js::Op,
    pc: nat,
    lay: lir::Layout,
    st: lir::St,
    p: Seq<lir::Instr>,
    rest: lir::Instr,
    fuel: nat,
)
    requires
        super::run::all_simple(p),
        fuel > p.len() + 8,
        super::run::exec(lay, p, st) is Exit,
    ensures
        lir::eval(lay, super::blocks::guarded(p, op, pc, rest), st, fuel) == super::run::exec(lay, p, st),
{
    super::run::lemma_chain(lay, p, st, (fuel - 1) as nat);
    reveal_with_fuel(lir::eval, 2);
}

/// The end of [`super::proplower::slot_addr_ins`]: `w2 + 8 slot`, checked.
pub open spec fn slot_tail() -> Seq<lir::Instr> {
    seq![
        super::lower::i64c(8),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 2, size: 8, code: super::lower::bounds_code() },
    ]
}

/// [`slot_tail`] with `w2` and the slot on the stack.
pub proof fn lemma_slot_tail(lay: lir::Layout, st: lir::St, base: Seq<lir::Val>, w2: u64, sl: u64)
    requires
        lay.len() > 2,
        st.stack == base.push(lir::Val::I64(w2)).push(lir::Val::I64(sl)),
        w2 as nat + 8 * sl as nat + 8 <= lay[2].bound,
        lay[2].bound <= 0x1_0000_0000_0000_0000,
    ensures
        super::run::exec(lay, slot_tail(), st) == lir::Outcome::Normal(
            st.with_stack(base.push(lir::Val::I64((w2 as nat + 8 * sl as nat) as u64))),
        ),
{
    lemma_mul_small(sl, 8);
    let t = (sl * 8) as u64;
    super::frame::lemma_add_small(w2, t);
    let a = (w2 + t) as u64;
    assert(a as nat == w2 as nat + 8 * sl as nat);
    let p3 = slot_tail();
    let s2b = st.with_stack(st.stack.push(lir::Val::I64(8)));
    let s3 = st.with_stack(base.push(lir::Val::I64(w2)).push(lir::Val::I64(t)));
    let s4 = st.with_stack(base.push(lir::Val::I64(a)));
    let r1 = p3.skip(1);
    let r2 = r1.skip(1);
    let r3 = r2.skip(1);
    assert(r3 =~= seq![lir::Instr::BoundsCheck { region: 2, size: 8, code: super::lower::bounds_code() }]);
    assert(r2 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add))] + r3);
    assert(r1 =~= seq![lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul))] + r2);
    assert(r3.skip(1) =~= Seq::<lir::Instr>::empty());
    assert(s4.stack.last() == lir::Val::I64(a));
    assert(super::run::exec(lay, r3.skip(1), s4) == lir::Outcome::Normal(s4));
    assert(super::run::exec(lay, r3, s4) == lir::Outcome::Normal(s4));
    assert(s3.stack[s3.stack.len() - 2] == lir::Val::I64(w2));
    assert(lir::below(s3.stack, 2).push(lir::Val::I64(a)) =~= s4.stack);
    assert(super::run::exec(lay, r2, s3) == lir::Outcome::Normal(s4));
    assert(s2b.stack[s2b.stack.len() - 2] == lir::Val::I64(sl));
    assert(lir::below(s2b.stack, 2).push(lir::Val::I64(t)) =~= s3.stack);
    assert(super::run::exec(lay, r1, s2b) == lir::Outcome::Normal(s4));
}

/// [`super::proplower::slot_addr_ins`]: push the offset of the slot the
/// cache entry names, when it is inside region 2.
pub proof fn lemma_slot_addr(lay: lir::Layout, st: lir::St, i: nat, ic: nat, v: u64)
    requires
        hit_pre(lay, st, i, ic, v),
        slot_off(lay, st.mem, i, super::propspec::word(lay, super::propspec::ic_region(), st.mem, 16 * ic + 8)) + 8
            <= lay[super::propspec::slot_region() as int].bound,
    ensures
        super::run::exec(lay, super::proplower::slot_addr_ins(ic), st) == lir::Outcome::Normal(
            st.with_stack(
                st.stack.push(
                    lir::Val::I64(slot_off(lay, st.mem, i, super::propspec::word(lay, super::propspec::ic_region(), st.mem, 16 * ic + 8)) as u64),
                ),
            ),
        ),
        super::run::all_simple(super::proplower::slot_addr_ins(ic)),
        super::proplower::slot_addr_ins(ic).len() == 12,
{
    let m = st.mem;
    let sl = super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic + 8);
    let w2 = super::propspec::ent(lay, m, i, 2);
    lemma_word_u64(lay, super::propspec::ic_region(), m, 16 * ic + 8);
    lemma_word_u64(lay, super::propspec::obj_region(), m, super::propspec::entry_off(i) + 16);
    assert(lay[2].base + lay[2].bound <= 0x1_0000_0000_0000_0000);
    let p1 = super::proplower::tbl_ld(2);
    let p2 = super::proplower::ic_ld(16 * ic + 8);
    let p3 = seq![
        super::lower::i64c(8),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Mul)),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::Add)),
        lir::Instr::BoundsCheck { region: 2, size: 8, code: super::lower::bounds_code() },
    ];
    let ins = super::proplower::slot_addr_ins(ic);
    assert(ins == p1 + p2 + p3);
    super::run::lemma_exec_concat(lay, p1 + p2, p3, st);
    super::run::lemma_exec_concat(lay, p1, p2, st);
    lemma_tbl_ld(lay, st, i, 2);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(w2 as u64)));
    lemma_ic_ld(lay, s1, 16 * ic + 8);
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(sl as u64)));
    lemma_mul_small(sl as u64, 8);
    let t = ((sl as u64) * 8) as u64;
    super::frame::lemma_add_small(w2 as u64, t);
    let a = ((w2 as u64) + t) as u64;
    assert(a as nat == slot_off(lay, m, i, sl));
    assert(p3 =~= slot_tail());
    lemma_slot_tail(lay, s2, st.stack, w2 as u64, sl as u64);
    assert(super::run::all_simple(ins)) by {
        assert forall|k: int| 0 <= k < ins.len() implies super::run::is_simple(#[trigger] ins[k]) by {
            assert(super::run::is_simple(ins[k]));
        }
    }
}

// ============================================================================
// Section: what a hit means
// ============================================================================

/// The code id of the frame is the same after a slot store: the store
/// changes no cell's generation or class.
pub proof fn lemma_frame_code_id_set_slot(s: js::State, i: nat, sl: nat, x: u64)
    requires
        s.heap.cells.dom().contains(i as u32),
    ensures
        js::frame_code_id(js::State { heap: set_slot(s.heap, i, sl, x), ..s }, s.fp) == js::frame_code_id(s, s.fp),
{
    let s2 = js::State { heap: set_slot(s.heap, i, sl, x), ..s };
    let u = s.region[(s.fp + js::hdr_callee()) as int];
    match js::decode(u) {
        js::Val::Ref(k, g) => {
            if k == i as u32 {
                assert(s2.heap.cells[k].generation == s.heap.cells[k].generation);
                assert(s2.heap.cells[k].class == s.heap.cells[k].class);
            } else {
                assert(s2.heap.cells[k] == s.heap.cells[k]);
                assert(s2.heap.cells.dom().contains(k) == s.heap.cells.dom().contains(k));
            }
        },
        _ => {},
    }
}

/// The facts a property op's proof takes from the related state: the cache
/// entry of site `ic` is in region 3, and a non-zero flag from the found
/// entry `i` of the object register's value means the fast path, on the
/// cell at `i`, through the cache entry whose words region 3 holds.
pub proof fn lemma_hit_sem(lay: lir::Layout, s: js::State, st: lir::St, op: js::Op, obj: nat, ic: nat, set: bool)
    requires
        super::propspec::rel_p(lay, s, st),
        js::state_wf(s),
        js::fetch(s) == op,
        op == (js::Op::GetProp { dst: op->GetProp_dst, obj: obj, key: op->GetProp_key, ic: ic }) || op
            == (js::Op::SetProp { obj: obj, key: op->SetProp_key, val: op->SetProp_val, ic: ic }),
    ensures
        ({
            let v = js::reg(s, obj);
            let i = index_of(v);
            let m = st.mem;
            let e = super::propspec::cur_ics(s)[ic as int];
            &&& 0 <= ic < super::propspec::cur_ics(s).len()
            &&& 16 * ic + 16 <= lay[super::propspec::ic_region() as int].bound
            &&& super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic) == e.shape
            &&& super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic + 8) == e.slot
            &&& super::propspec::in_table(lay, i) && hit_flag(lay, m, i, ic, v, set) != 0 ==> {
                &&& super::propspec::described(lay, m, i)
                &&& i < 0x1_0000_0000
                &&& js::fast_path(s, op)
                &&& js::live_cell(s.heap, v) == Some(s.heap.cells[i as u32])
                &&& js::ref_index(v) == i as u32
                &&& s.heap.cells.dom().contains(i as u32)
                &&& e.slot < super::propspec::ent(lay, m, i, 3)
                &&& slot_off(lay, m, i, e.slot) + 8 <= lay[super::propspec::slot_region() as int].bound
                &&& super::propspec::word(lay, super::propspec::slot_region(), m, slot_off(lay, m, i, e.slot))
                    == s.heap.cells[i as u32].slots[e.slot as int] as nat
            }
        }),
{
    super::proofs::lemma_state_facts(s);
    let fid = js::frame_code_id(s, s.fp);
    assert(js::frame_wf(s, s.fp));
    assert(fid < s.codes.len());
    assert(s.ics[fid as int].len() == s.codes[fid as int].nics);
    let ics = super::propspec::cur_ics(s);
    assert(ic < ics.len());
    assert(16 * ic + 16 <= 16 * ics.len()) by (nonlinear_arith)
        requires
            ic < ics.len(),
    ;
    assert(ics[ic as int] == ics[ic as int]);
    let v = js::reg(s, obj);
    let i = index_of(v);
    let m = st.mem;
    let e = ics[ic as int];
    if super::propspec::in_table(lay, i) && hit_flag(lay, m, i, ic, v, set) != 0 {
        lemma_hit_facts(lay, m, i, ic, v, set);
        assert(super::propspec::entry_rel(lay, s.heap, m, i));
        let c = s.heap.cells[i as u32];
        assert(super::propspec::described(lay, m, i));
        assert(v == js::enc_ref(i as u32, c.generation));
        clazel_js_vm::lemmas::lemma_decode_enc_ref(i as u32, c.generation);
        assert(js::live_cell(s.heap, v) == Some(c));
        assert(js::is_prop_holder(c));
        assert(js::ic_hit(c, e));
        let w2 = super::propspec::ent(lay, m, i, 2);
        let w3 = super::propspec::ent(lay, m, i, 3);
        assert(w2 + 8 * e.slot + 8 <= w2 + 8 * w3) by (nonlinear_arith)
            requires
                e.slot < w3,
        ;
        assert(super::propspec::word(lay, super::propspec::slot_region(), m, (w2 + 8 * (e.slot as int)) as nat) == c.slots[e.slot as int] as nat);
    }
}

// ============================================================================
// Section: the ops
// ============================================================================

/// A load of 8 bytes at an index on the stack, inside the region.
pub proof fn lemma_load(lay: lir::Layout, r: lir::RegionId, st: lir::St, ix: u64)
    requires
        r < lay.len(),
        ix as nat + 8 <= lay[r as int].bound,
        st.stack.len() >= 1,
        st.stack.last() == lir::Val::I64(ix),
    ensures
        super::run::exec(lay, seq![lir::Instr::Load { region: r, ty: lir::Ty::I64 }], st) == lir::Outcome::Normal(
            st.with_stack(
                lir::below(st.stack, 1).push(lir::Val::I64(super::propspec::word(lay, r, st.mem, ix as nat) as u64)),
            ),
        ),
{
    reveal_with_fuel(super::run::exec, 2);
    let n = st.stack.len();
    assert(st.stack[n - 1] == st.stack.last());
    assert(lir::masked(lay[r as int].bound, ix as nat) == ix as nat);
    assert(seq![lir::Instr::Load { region: r, ty: lir::Ty::I64 }].skip(1) =~= Seq::<lir::Instr>::empty());
}

/// The antecedents of [`super::contract::lowers_p`] for one state.
pub open spec fn pre_p(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
) -> bool {
    &&& fuel >= lower_fuel()
    &&& super::propspec::rel_p(lay, s, st)
    &&& st.stack == Seq::<lir::Val>::empty()
    &&& js::state_wf(s)
    &&& js::cur_code(s) == c
    &&& s.pc == pc
    &&& js::fetch(s) == op
    &&& handler_complete(s, op)
}

/// The prefix of a property lowering when the entry is not in the table:
/// an exit to the handler with no operand, which refines `step`.
pub proof fn lemma_prop_not_in_table(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
    obj: nat,
    ic: nat,
    set: bool,
    rest: lir::Instr,
)
    requires
        pre_p(c, op, pc, lay, s, st, fuel),
        js::reg_ok(js::cur_code(s), obj),
        !super::propspec::in_table(lay, index_of(js::reg(s, obj))),
        super::run::all_simple(super::proplower::hit_ins(ic, set)),
        super::proplower::hit_ins(ic, set).len() <= 44,
    ensures
        super::propspec::outcome_refines_p(
            lay,
            s,
            op,
            lbl,
            lir::eval(
                lay,
                super::blocks::guarded(
                    super::proplower::find_ins(obj, js::op_handler(op)) + super::proplower::hit_ins(ic, set),
                    op,
                    pc,
                    rest,
                ),
                st,
                fuel,
            ),
        ),
{
    let h = js::op_handler(op);
    let v = js::reg(s, obj);
    let f = super::proplower::find_ins(obj, h);
    let g = super::proplower::hit_ins(ic, set);
    lemma_find(lay, s, st, obj, h);
    super::run::lemma_exec_concat(lay, f, g, st);
    let p = f + g;
    assert(super::run::all_simple(p)) by {
        assert forall|k: int| 0 <= k < p.len() implies super::run::is_simple(#[trigger] p[k]) by {
            if k < f.len() {
                assert(p[k] == f[k]);
            } else {
                assert(p[k] == g[k - f.len()]);
            }
        }
    }
    lemma_guarded_prefix_exit(op, pc, lay, st, p, rest, fuel);
    assert(super::propspec::rel_p(lay, s, found(st, v)));
}

/// `GetProp` satisfies its statement.
pub proof fn lemma_get_prop(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
)
    requires
        pre_p(c, op, pc, lay, s, st, fuel),
        op is GetProp,
    ensures
        super::propspec::outcome_refines_p(
            lay,
            s,
            op,
            lbl,
            lir::eval(lay, super::proplower::lower_get_prop(op->GetProp_dst, op->GetProp_obj, op->GetProp_ic, op, pc), st, fuel),
        ),
{
    let dst = op->GetProp_dst;
    let obj = op->GetProp_obj;
    let ic = op->GetProp_ic;
    super::proofs::lemma_state_facts(s);
    assert(js::op_wf(js::cur_code(s), op));
    let h = js::op_handler(op);
    let v = js::reg(s, obj);
    let i = index_of(v);
    let m = st.mem;
    let f = super::proplower::find_ins(obj, h);
    let g = super::proplower::hit_ins(ic, false);
    let p = f + g;
    let off = reg_off(dst);
    let val = super::proplower::slot_addr_ins(ic).push(lir::Instr::Load { region: 2, ty: lir::Ty::I64 });
    let rest = super::run::chain(super::lower::store_ins(off, val));
    lemma_find(lay, s, st, obj, h);
    lemma_hit_sem(lay, s, st, op, obj, ic, false);
    let fs = found(st, v);
    if !super::propspec::in_table(lay, i) {
        lemma_hit_simple(ic, false);
        lemma_prop_not_in_table(c, op, pc, lbl, lay, s, st, fuel, obj, ic, false, rest);
        return;
    }
    assert(hit_pre(lay, fs, i, ic, v));
    lemma_hit(lay, fs, i, ic, v, false);
    let flag = hit_flag(lay, m, i, ic, v, false);
    let st2 = fs.with_stack(seq![lir::Val::I32(flag)]);
    super::run::lemma_exec_concat(lay, f, g, st);
    assert(super::run::all_simple(p)) by {
        assert forall|k: int| 0 <= k < p.len() implies super::run::is_simple(#[trigger] p[k]) by {
            if k < f.len() {
                assert(p[k] == f[k]);
            } else {
                assert(p[k] == g[k - f.len()]);
            }
        }
    }
    assert(st2.with_stack(Seq::<lir::Val>::empty()) == fs);
    if flag == 0 {
        lemma_guarded_miss(op, pc, lbl, lay, s, st, st2, p, rest, fuel);
        return;
    }
    super::blocks::lemma_guarded(op, pc, lbl, lay, s, st, st2, p, rest, flag, fuel);
    // The hit: the slot's value into the destination register.
    let e = super::propspec::cur_ics(s)[ic as int];
    let cell = s.heap.cells[i as u32];
    let x = cell.slots[e.slot as int];
    let a = slot_off(lay, m, i, e.slot);
    super::proofs::lemma_reg_slot_ok(s, dst);
    let sa = fs.with_stack(fs.stack.push(lir::Val::I64((8 * s.fp + off) as u64)));
    assert(hit_pre(lay, sa, i, ic, v));
    lemma_slot_addr(lay, sa, i, ic, v);
    let sb = sa.with_stack(sa.stack.push(lir::Val::I64(a as u64)));
    assert((a as u64) as nat == a);
    lemma_load(lay, 2, sb, a as u64);
    let ld = seq![lir::Instr::Load { region: 2, ty: lir::Ty::I64 }];
    assert(val == super::proplower::slot_addr_ins(ic) + ld);
    super::run::lemma_exec_concat(lay, super::proplower::slot_addr_ins(ic), ld, sa);
    lemma_word_u64(lay, super::propspec::slot_region(), m, a);
    let mid = sa.with_stack(sa.stack.push(lir::Val::I64(x)));
    assert(lir::below(sb.stack, 1).push(lir::Val::I64(super::propspec::word(lay, 2, m, a) as u64)) =~= mid.stack);
    assert(super::run::exec(lay, val, sa) == lir::Outcome::Normal(mid));
    assert(locals_rel(s, mid.locals));
    super::frame::lemma_exec_store(lay, s, fs, off, val, x, mid);
    let ins = super::lower::store_ins(off, val);
    super::proofs::lemma_blocks_simple(off, 0);
    assert(super::run::all_simple(val)) by {
        assert forall|k: int| 0 <= k < val.len() implies super::run::is_simple(#[trigger] val[k]) by {
            if k < 12 {
                assert(val[k] == super::proplower::slot_addr_ins(ic)[k]);
            }
        }
    }
    assert(super::run::all_simple(ins)) by {
        assert forall|k: int| 0 <= k < ins.len() implies super::run::is_simple(#[trigger] ins[k]) by {
            if k < 4 {
                assert(ins[k] == super::lower::addr_ins(off)[k]);
            } else if k < 4 + val.len() {
                assert(ins[k] == val[k - 4]);
            }
        }
    }
    assert(ins.len() == 18);
    super::run::lemma_chain(lay, ins, fs, (fuel - 2) as nat);
    let j = (s.fp + off / 8) as int;
    let st3 = lir::St { stack: fs.stack, locals: mid.locals, mem: lir::write_le(m, slot_addr(lay, j), x as nat, 8) };
    let s2 = js::fast_step(s, op);
    assert(s2 == js::next(js::set_reg(s, dst, x)));
    let sr = js::State { region: s.region.update(j, x), ..s };
    assert(s2 == js::State { pc: s.pc + 1, ..sr });
    super::proofs::lemma_rel_pc(lay, sr, st3, s.pc + 1);
    assert(slot_addr(lay, j) == lay[0].base + 8 * j);
    assert(8 * j + 8 <= lay[0].bound);
    lemma_heap_rel_other_store(lay, s.heap, m, 0, (8 * j) as nat, x as nat);
    lemma_ic_rel_frame_store(lay, super::propspec::cur_ics(s), m, 0, (8 * j) as nat, x as nat);
    assert(s2.region[(s.fp + js::hdr_callee()) as int] == s.region[(s.fp + js::hdr_callee()) as int]);
    assert(js::frame_code_id(s2, s2.fp) == js::frame_code_id(s, s.fp));
    assert(super::propspec::cur_ics(s2) == super::propspec::cur_ics(s));
    assert(super::propspec::rel_p(lay, s2, st3));
}

/// The store of a `SetProp` hit, from the found state.
pub proof fn lemma_set_rest(lay: lir::Layout, s: js::State, fs: lir::St, i: nat, ic: nat, v: u64, vr: nat)
    requires
        rel(lay, s, fs),
        js::state_wf(s),
        js::reg_ok(js::cur_code(s), vr),
        hit_pre(lay, fs, i, ic, v),
        fs.stack == Seq::<lir::Val>::empty(),
        slot_off(lay, fs.mem, i, super::propspec::word(lay, super::propspec::ic_region(), fs.mem, 16 * ic + 8)) + 8
            <= lay[super::propspec::slot_region() as int].bound,
    ensures
        ({
            let sl = super::propspec::word(lay, super::propspec::ic_region(), fs.mem, 16 * ic + 8);
            let a = slot_off(lay, fs.mem, i, sl);
            let ins = (super::proplower::slot_addr_ins(ic) + super::lower::load_ins(reg_off(vr))).push(
                lir::Instr::Store { region: 2, ty: lir::Ty::I64 },
            );
            &&& super::run::all_simple(ins)
            &&& ins.len() == 18
            &&& super::run::exec(lay, ins, fs) == lir::Outcome::Normal(
                lir::St {
                    stack: Seq::<lir::Val>::empty(),
                    locals: fs.locals,
                    mem: lir::write_le(fs.mem, lay[2].base + a, js::reg(s, vr) as nat, 8),
                },
            )
        }),
{
    let m = fs.mem;
    let sl = super::propspec::word(lay, super::propspec::ic_region(), m, 16 * ic + 8);
    let a = slot_off(lay, m, i, sl);
    let x = js::reg(s, vr);
    let sai = super::proplower::slot_addr_ins(ic);
    let ldv = super::lower::load_ins(reg_off(vr));
    let stor = lir::Instr::Store { region: 2, ty: lir::Ty::I64 };
    let ins = (sai + ldv).push(stor);
    super::proofs::lemma_reg_slot_ok(s, vr);
    lemma_slot_addr(lay, fs, i, ic, v);
    let sb = fs.with_stack(seq![lir::Val::I64(a as u64)]);
    assert(fs.stack.push(lir::Val::I64(a as u64)) =~= sb.stack);
    assert(rel(lay, s, sb));
    super::frame::lemma_exec_load(lay, s, sb, reg_off(vr));
    assert(s.region[(s.fp + reg_off(vr) / 8) as int] == x);
    let sc = sb.with_stack(sb.stack.push(lir::Val::I64(x)));
    super::run::lemma_exec_concat(lay, sai, ldv, fs);
    let m2 = lir::write_le(m, lay[2].base + a, x as nat, 8);
    let st3 = lir::St { stack: Seq::<lir::Val>::empty(), locals: fs.locals, mem: m2 };
    assert(lay[2].base + lay[2].bound <= 0x1_0000_0000_0000_0000);
    assert((a as u64) as nat == a);
    assert(lir::masked(lay[2].bound, a) == a);
    assert(super::run::exec(lay, seq![stor], sc) == lir::Outcome::Normal(st3)) by {
        reveal_with_fuel(super::run::exec, 2);
        assert(seq![stor].skip(1) =~= Seq::<lir::Instr>::empty());
        assert(sc.stack[sc.stack.len() - 2] == lir::Val::I64(a as u64));
        assert(sc.stack[sc.stack.len() - 1] == lir::Val::I64(x));
        assert(lir::below(sc.stack, 2) =~= Seq::<lir::Val>::empty());
    }
    assert(ins == (sai + ldv) + seq![stor]);
    super::run::lemma_exec_concat(lay, sai + ldv, seq![stor], fs);
    super::proofs::lemma_blocks_simple(reg_off(vr), 0);
    assert(super::run::all_simple(ins)) by {
        assert forall|k: int| 0 <= k < ins.len() implies super::run::is_simple(#[trigger] ins[k]) by {
            if k < 12 {
                assert(ins[k] == sai[k]);
            } else if k < 17 {
                assert(ins[k] == ldv[k - 12]);
            }
        }
    }
}

/// `SetProp` satisfies its statement.
pub proof fn lemma_set_prop(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
)
    requires
        pre_p(c, op, pc, lay, s, st, fuel),
        op is SetProp,
    ensures
        super::propspec::outcome_refines_p(
            lay,
            s,
            op,
            lbl,
            lir::eval(lay, super::proplower::lower_set_prop(op->SetProp_obj, op->SetProp_val, op->SetProp_ic, op, pc), st, fuel),
        ),
{
    let obj = op->SetProp_obj;
    let vr = op->SetProp_val;
    let ic = op->SetProp_ic;
    super::proofs::lemma_state_facts(s);
    assert(js::op_wf(js::cur_code(s), op));
    let h = js::op_handler(op);
    let v = js::reg(s, obj);
    let i = index_of(v);
    let m = st.mem;
    let f = super::proplower::find_ins(obj, h);
    let g = super::proplower::hit_ins(ic, true);
    let p = f + g;
    let sai = super::proplower::slot_addr_ins(ic);
    let ldv = super::lower::load_ins(reg_off(vr));
    let stor = lir::Instr::Store { region: 2, ty: lir::Ty::I64 };
    let ins = (sai + ldv).push(stor);
    let rest = super::run::chain(ins);
    lemma_find(lay, s, st, obj, h);
    lemma_hit_sem(lay, s, st, op, obj, ic, true);
    let fs = found(st, v);
    if !super::propspec::in_table(lay, i) {
        lemma_hit_simple(ic, true);
        lemma_prop_not_in_table(c, op, pc, lbl, lay, s, st, fuel, obj, ic, true, rest);
        return;
    }
    assert(hit_pre(lay, fs, i, ic, v));
    lemma_hit(lay, fs, i, ic, v, true);
    let flag = hit_flag(lay, m, i, ic, v, true);
    let st2 = fs.with_stack(seq![lir::Val::I32(flag)]);
    super::run::lemma_exec_concat(lay, f, g, st);
    assert(super::run::all_simple(p)) by {
        assert forall|k: int| 0 <= k < p.len() implies super::run::is_simple(#[trigger] p[k]) by {
            if k < f.len() {
                assert(p[k] == f[k]);
            } else {
                assert(p[k] == g[k - f.len()]);
            }
        }
    }
    assert(st2.with_stack(Seq::<lir::Val>::empty()) == fs);
    if flag == 0 {
        lemma_guarded_miss(op, pc, lbl, lay, s, st, st2, p, rest, fuel);
        return;
    }
    super::blocks::lemma_guarded(op, pc, lbl, lay, s, st, st2, p, rest, flag, fuel);
    // The hit: the value register into the slot.
    let e = super::propspec::cur_ics(s)[ic as int];
    let x = js::reg(s, vr);
    let a = slot_off(lay, m, i, e.slot);
    let m2 = lir::write_le(m, lay[2].base + a, x as nat, 8);
    let st3 = lir::St { stack: Seq::<lir::Val>::empty(), locals: fs.locals, mem: m2 };
    lemma_set_rest(lay, s, fs, i, ic, v, vr);
    super::run::lemma_chain(lay, ins, fs, (fuel - 2) as nat);
    // The bytecode side.
    let cell = s.heap.cells[i as u32];
    let s2 = js::fast_step(s, op);
    let hp = set_slot(s.heap, i, e.slot, x);
    assert(s2 == js::next(js::State { heap: hp, ..s }));
    lemma_heap_rel_slot_store(lay, s.heap, m, i, e.slot, x);
    lemma_frame_code_id_set_slot(s, i, e.slot, x);
    lemma_ic_rel_frame_store(lay, super::propspec::cur_ics(s), m, 2, a, x as nat);
    assert(super::propspec::cur_ics(s2) == super::propspec::cur_ics(s));
    assert(mem_rel(lay, s2.region, m2)) by {
        assert forall|j: int| 0 <= j < s2.region.len() implies lir::read_le(m2, slot_addr(lay, j), 8)
            == #[trigger] s2.region[j] as nat by {
            assert(mem_rel(lay, s.region, m));
            assert(s.region[j] == s.region[j]);
            lemma_word_other(lay, m, 2, a, x as nat, 0, (8 * j) as nat);
        }
    }
    assert(rel(lay, s2, st3));
    assert(super::propspec::rel_p(lay, s2, st3));
}

/// **The theorem of this slice**: the lowerings of `GetProp` and `SetProp`
/// satisfy [`super::contract::lowers_p`].
pub proof fn lemma_lower_prop_refines(c: js::Code, op: js::Op, pc: nat, lbl: nat)
    requires
        super::propspec::prop_op(op),
    ensures
        super::contract::lowers_p(c, op, pc, lbl, super::lower::lower(c, op, pc, lbl)),
{
    let code = super::lower::lower(c, op, pc, lbl);
    assert forall|lay: lir::Layout, s: js::State, st: lir::St, fuel: nat|
        #![trigger lir::eval(lay, code, st, fuel), super::propspec::rel_p(lay, s, st)]
        fuel >= lower_fuel() && super::propspec::rel_p(lay, s, st) && st.stack == Seq::<lir::Val>::empty() && js::state_wf(s)
            && js::cur_code(s) == c && s.pc == pc && js::fetch(s) == op && handler_complete(s, op)
            && fp_is_number() && cvt_is_number() implies super::propspec::outcome_refines_p(
        lay,
        s,
        op,
        lbl,
        lir::eval(lay, code, st, fuel),
    ) by {
        match op {
            js::Op::GetProp { .. } => {
                lemma_get_prop(c, op, pc, lbl, lay, s, st, fuel);
            },
            js::Op::SetProp { .. } => {
                lemma_set_prop(c, op, pc, lbl, lay, s, st, fuel);
            },
            _ => {},
        }
    }
}

} // verus!
