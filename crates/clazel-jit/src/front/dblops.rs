//! The fast path of `Add`, `Sub`, `Mul` and `Div` on two Numbers that are
//! not both int32s ([`super::lower::lower_dbl`]) refines `step`, **under the
//! hypotheses** that LIR's `f64` operators are the Number operations on
//! doubles ([`fp_is_number`], modelling choice 9) and that LIR's
//! `f64.convert_i32_s` is the semantics' int32-to-double conversion
//! ([`cvt_is_number`], modelling choice 10).
//!
//! Bottom up: the bit tests ([`lemma_is_double_bits`], [`lemma_nan_bits`]),
//! the blocks as [`super::run::exec`] of their lists ([`lemma_exec_dbl_test`],
//! [`lemma_exec_num_test`], [`lemma_exec_cvt_sel`], [`lemma_exec_dbl_val`]),
//! the store ([`lemma_dbl_store`]), the arm that converts, stores and
//! branches out of the block ([`lemma_dbl_arm`]), the fast path
//! ([`lemma_dbl_try`]), and the block with the rest after it
//! ([`lemma_dbl_op`]).

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

broadcast use {super::blocks::lemma_below_push1, super::blocks::lemma_below_push2};

/// `is_double` on the bits: below the int32 tag, and no NaN but the
/// canonical one (a NaN's magnitude is above the infinity's).
pub proof fn lemma_is_double_bits(v: u64)
    ensures
        ((v >> 48u64) < 0xFFF9u64 && ((v & 0x7FFF_FFFF_FFFF_FFFFu64) <= 0x7FF0_0000_0000_0000u64
            || v == 0x7FF8_0000_0000_0000u64)) <==> js::is_double(v),
{
    assert(((v >> 48u64) < 0xFFF9u64 && ((v & 0x7FFF_FFFF_FFFF_FFFFu64) <= 0x7FF0_0000_0000_0000u64
        || v == 0x7FF8_0000_0000_0000u64)) <==> ((v >> 48u64) < 0xFFF9u64 && ((((v >> 52u64)
        & 0x7FFu64) == 0x7FFu64 && (v & 0xF_FFFF_FFFF_FFFFu64) != 0u64) ==> v
        == 0x7FF8_0000_0000_0000u64))) by (bit_vector);
}

/// A NaN is a pattern whose magnitude is above the infinity's.
pub proof fn lemma_nan_bits(r: u64)
    ensures
        ((r & 0x7FFF_FFFF_FFFF_FFFFu64) > 0x7FF0_0000_0000_0000u64) <==> js::is_nan(r),
{
    assert(((r & 0x7FFF_FFFF_FFFF_FFFFu64) > 0x7FF0_0000_0000_0000u64) <==> (((r >> 52u64)
        & 0x7FFu64) == 0x7FFu64 && (r & 0xF_FFFF_FFFF_FFFFu64) != 0u64)) by (bit_vector);
}

/// `i64.shr_u` by 48 is the machine shift.
pub proof fn lemma_shr48(v: u64)
    ensures
        lir::ibin64(lir::IBin::ShrU, v, 48) == (v >> 48u64),
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    assert(lir::pow2(48) == 0x1_0000_0000_0000);
    assert(((v as int) / 0x1_0000_0000_0000int) as u64 == (v >> 48u64)) by (bit_vector);
}

/// The first test of [`super::lower::dbl_test`]: the tag is below the int32
/// tag.
pub proof fn lemma_exec_tag_below(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(
            lay,
            super::lower::dbl_test(x).subrange(0, 5),
            st,
        ) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(lir::bool_i32((v >> 48u64) < 0xFFF9u64)))),
        ),
{
    lemma_shr48(v);
    let p = super::lower::dbl_test(x).subrange(0, 5);
    assert(p =~= seq![
        lir::Instr::LocalGet(x),
        super::lower::i64c(48),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::ShrU)),
        super::lower::i64c(0xFFF9),
        super::lower::cmp64(lir::ICmp::LtU),
    ]);
    reveal_with_fuel(super::run::exec, 6);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(v)));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(48)));
    let s3 = st.with_stack(st.stack.push(lir::Val::I64(v >> 48u64)));
    let s4 = s3.with_stack(s3.stack.push(lir::Val::I64(0xFFF9)));
    assert(lir::below(s2.stack, 2) =~= st.stack);
    assert(lir::below(s4.stack, 2) =~= st.stack);
}

/// The second test: the magnitude is at most the infinity's.
pub proof fn lemma_exec_not_nan(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(
            lay,
            super::lower::dbl_test(x).subrange(5, 10),
            st,
        ) == lir::Outcome::Normal(
            st.with_stack(
                st.stack.push(
                    lir::Val::I32(
                        lir::bool_i32((v & 0x7FFF_FFFF_FFFF_FFFFu64) <= 0x7FF0_0000_0000_0000u64),
                    ),
                ),
            ),
        ),
{
    let p = super::lower::dbl_test(x).subrange(5, 10);
    assert(p =~= seq![
        lir::Instr::LocalGet(x),
        super::lower::i64c(0x7FFF_FFFF_FFFF_FFFF),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(0x7FF0_0000_0000_0000),
        super::lower::cmp64(lir::ICmp::LeU),
    ]);
    reveal_with_fuel(super::run::exec, 6);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(v)));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(0x7FFF_FFFF_FFFF_FFFF)));
    let s3 = st.with_stack(st.stack.push(lir::Val::I64(v & 0x7FFF_FFFF_FFFF_FFFFu64)));
    let s4 = s3.with_stack(s3.stack.push(lir::Val::I64(0x7FF0_0000_0000_0000)));
    assert(lir::below(s2.stack, 2) =~= st.stack);
    assert(lir::below(s4.stack, 2) =~= st.stack);
}

/// The third test: the word is the canonical NaN.
pub proof fn lemma_exec_is_canon(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(
            lay,
            super::lower::dbl_test(x).subrange(10, 13),
            st,
        ) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(lir::bool_i32(v == js::CANON_NAN)))),
        ),
{
    let p = super::lower::dbl_test(x).subrange(10, 13);
    assert(p =~= seq![
        lir::Instr::LocalGet(x),
        super::lower::i64c(js::CANON_NAN),
        super::lower::cmp64(lir::ICmp::Eq),
    ]);
    reveal_with_fuel(super::run::exec, 4);
    let s1 = st.with_stack(st.stack.push(lir::Val::I64(v)));
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I64(js::CANON_NAN)));
    assert(lir::below(s2.stack, 2) =~= st.stack);
}

/// [`super::lower::dbl_test`] pushes whether the word in local `x` is a
/// double value.
#[verifier::rlimit(200)]
pub proof fn lemma_exec_dbl_test(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(lay, super::lower::dbl_test(x), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(lir::bool_i32(js::is_double(v))))),
        ),
{
    let t = super::lower::dbl_test(x);
    let p1 = t.subrange(0, 5);
    let p2 = t.subrange(5, 10);
    let p3 = t.subrange(10, 13);
    let p4 = t.subrange(13, 15);
    assert(t =~= ((p1 + p2) + p3) + p4);
    let b1 = lir::bool_i32((v >> 48u64) < 0xFFF9u64);
    let b2 = lir::bool_i32((v & 0x7FFF_FFFF_FFFF_FFFFu64) <= 0x7FF0_0000_0000_0000u64);
    let b3 = lir::bool_i32(v == js::CANON_NAN);
    lemma_exec_tag_below(lay, st, x, v);
    let s1 = st.with_stack(st.stack.push(lir::Val::I32(b1)));
    lemma_exec_not_nan(lay, s1, x, v);
    let s2 = s1.with_stack(s1.stack.push(lir::Val::I32(b2)));
    super::trace::lemma_exec_app(lay, p1, p2, st, s1);
    lemma_exec_is_canon(lay, s2, x, v);
    let s3 = s2.with_stack(s2.stack.push(lir::Val::I32(b3)));
    super::trace::lemma_exec_app(lay, p1 + p2, p3, st, s2);
    // or, and
    assert(p4 =~= seq![
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::Or)),
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And)),
    ]);
    reveal_with_fuel(super::run::exec, 3);
    let s4 = s1.with_stack(s1.stack.push(lir::Val::I32(b2 | b3)));
    assert(lir::below(s3.stack, 2) =~= s1.stack);
    assert(lir::below(s4.stack, 2) =~= st.stack);
    let r = b1 & (b2 | b3);
    super::trace::lemma_exec_app(lay, (p1 + p2) + p3, p4, st, s3);
    lemma_is_double_bits(v);
    assert(r == lir::bool_i32(js::is_double(v))) by {
        assert(b1 == 0 || b1 == 1);
        assert(b2 == 0 || b2 == 1);
        assert(b3 == 0 || b3 == 1);
        assert((0u32 | 0u32) == 0u32 && (0u32 | 1u32) == 1u32 && (1u32 | 0u32) == 1u32 && (1u32
            | 1u32) == 1u32) by (bit_vector);
        assert((0u32 & 0u32) == 0u32 && (0u32 & 1u32) == 0u32 && (1u32 & 0u32) == 0u32 && (1u32
            & 1u32) == 1u32) by (bit_vector);
    }
}

/// [`super::lower::dbl_val`] pushes the encoded value of the `f64` operator
/// on the words in locals 1 and 2, and sets local 3 to the raw result.
#[verifier::rlimit(300)]
pub proof fn lemma_exec_dbl_val(lay: lir::Layout, st: lir::St, f: lir::FBin, va: u64, vb: u64)
    requires
        st.locals.len() == nlocals(),
        st.locals[1] == lir::Val::I64(va),
        st.locals[2] == lir::Val::I64(vb),
    ensures
        ({
            let r = lir::fbin(f, va, vb);
            super::run::exec(lay, super::lower::dbl_val(f), st) == lir::Outcome::Normal(
                lir::St {
                    stack: st.stack.push(lir::Val::I64(js::enc_double(r))),
                    locals: st.locals.update(3, lir::Val::I64(r)),
                    mem: st.mem,
                },
            )
        }),
{
    let r = lir::fbin(f, va, vb);
    let v = super::lower::dbl_val(f);
    let p1 = v.subrange(0, 7);
    let p2 = v.subrange(7, 15);
    assert(v =~= p1 + p2);
    // p1: r into local 3
    assert(p1 =~= seq![
        lir::Instr::LocalGet(1),
        lir::Instr::Un(lir::UnOp::F64ReinterpretI64),
        lir::Instr::LocalGet(2),
        lir::Instr::Un(lir::UnOp::F64ReinterpretI64),
        lir::Instr::Bin(lir::BinOp::F64(f)),
        lir::Instr::Un(lir::UnOp::I64ReinterpretF64),
        lir::Instr::LocalSet(3),
    ]);
    reveal_with_fuel(super::run::exec, 8);
    let a1 = st.with_stack(st.stack.push(lir::Val::I64(va)));
    let a2 = st.with_stack(st.stack.push(lir::Val::F64(va)));
    let a3 = a2.with_stack(a2.stack.push(lir::Val::I64(vb)));
    let a4 = a2.with_stack(a2.stack.push(lir::Val::F64(vb)));
    let a5 = st.with_stack(st.stack.push(lir::Val::F64(r)));
    let a6 = st.with_stack(st.stack.push(lir::Val::I64(r)));
    let l3 = st.locals.update(3, lir::Val::I64(r));
    let a7 = lir::St { stack: st.stack, locals: l3, mem: st.mem };
    assert(lir::below(a4.stack, 2) =~= st.stack);
    assert(a6.stack.drop_last() =~= st.stack);
    assert(super::run::exec(lay, p1, st) == lir::Outcome::Normal(a7));
    // p2: the select
    assert(p2 =~= seq![
        super::lower::i64c(js::CANON_NAN),
        lir::Instr::LocalGet(3),
        lir::Instr::LocalGet(3),
        super::lower::i64c(0x7FFF_FFFF_FFFF_FFFF),
        lir::Instr::Bin(lir::BinOp::I64(lir::IBin::And)),
        super::lower::i64c(0x7FF0_0000_0000_0000),
        super::lower::cmp64(lir::ICmp::GtU),
        lir::Instr::Select,
    ]);
    reveal_with_fuel(super::run::exec, 9);
    let base = a7.stack.push(lir::Val::I64(js::CANON_NAN)).push(lir::Val::I64(r));
    let b3 = a7.with_stack(base.push(lir::Val::I64(r)));
    let b4 = a7.with_stack(b3.stack.push(lir::Val::I64(0x7FFF_FFFF_FFFF_FFFF)));
    let b5 = a7.with_stack(base.push(lir::Val::I64(r & 0x7FFF_FFFF_FFFF_FFFFu64)));
    let b6 = a7.with_stack(b5.stack.push(lir::Val::I64(0x7FF0_0000_0000_0000)));
    let c = lir::bool_i32((r & 0x7FFF_FFFF_FFFF_FFFFu64) > 0x7FF0_0000_0000_0000u64);
    let b7 = a7.with_stack(base.push(lir::Val::I32(c)));
    assert(lir::below(b4.stack, 2) =~= base);
    assert(lir::below(b6.stack, 2) =~= base);
    assert(lir::below(b7.stack, 3) =~= a7.stack);
    lemma_nan_bits(r);
    let out = lir::St {
        stack: st.stack.push(lir::Val::I64(js::enc_double(r))),
        locals: l3,
        mem: st.mem,
    };
    assert(super::run::exec(lay, p2, a7) == lir::Outcome::Normal(out));
    super::trace::lemma_exec_app(lay, p1, p2, st, a7);
}


// ============================================================================
// Section: the fast path
// ============================================================================

/// The state after the operands are loaded into scratch locals 1 and 2.
pub open spec fn dbl_st(st: lir::St, va: u64, vb: u64) -> lir::St {
    lir::St {
        stack: Seq::<lir::Val>::empty(),
        locals: st.locals.update(1, lir::Val::I64(va)).update(2, lir::Val::I64(vb)),
        mem: st.mem,
    }
}

/// The operands take the fast path: both are Numbers, not both int32s.
pub open spec fn takes(va: u64, vb: u64) -> bool {
    js::is_number(va) && js::is_number(vb) && !(js::is_int32(va) && js::is_int32(vb))
}

/// What the proofs need of an op with a fast path `f` on registers `(dst,
/// a, b)`: it does not jump, its registers are in range, its fast path is
/// "both operands are Numbers", and when the operands take the path its
/// fast step stores the encoded Number operation on the doubles they stand
/// for (`num_bits`).
pub open spec fn dbl_ctx(op: js::Op, s: js::State, f: lir::FBin, dst: nat, a: nat, b: nat) -> bool {
    &&& jump_target(op) is None
    &&& js::reg_ok(js::cur_code(s), dst)
    &&& js::reg_ok(js::cur_code(s), a)
    &&& js::reg_ok(js::cur_code(s), b)
    &&& js::fast_path(s, op) <==> (js::is_number(js::reg(s, a)) && js::is_number(js::reg(s, b)))
    &&& takes(js::reg(s, a), js::reg(s, b)) ==> js::fast_step(s, op) == js::next(
        js::set_reg(
            s,
            dst,
            js::enc_double(number_op(f, js::num_bits(js::reg(s, a)), js::num_bits(js::reg(s, b)))),
        ),
    )
}

/// A double value is a Number, not an int32, and its own bits.
pub proof fn lemma_double_facts(v: u64)
    requires
        js::is_double(v),
    ensures
        js::decode(v) == js::Val::Double(v),
        js::is_number(v),
        !js::is_int32(v),
        js::num_bits(v) == v,
{
}

/// A Number is a double value or an int32.
pub proof fn lemma_number_cases(v: u64)
    ensures
        js::is_number(v) <==> (js::is_double(v) || js::is_int32(v)),
{
}

/// A word that is neither a NaN nor an infinity has a tag below the int32
/// tag.
pub proof fn lemma_finite_tag(b: u64)
    requires
        !js::is_nan(b),
        !js::is_inf(b),
    ensures
        js::is_double(b),
{
    assert(!((((b >> 52u64) & 0x7FFu64) == 0x7FFu64 && (b & 0xF_FFFF_FFFF_FFFFu64) != 0u64) || b
        == 0x7FF0_0000_0000_0000u64 || b == 0xFFF0_0000_0000_0000u64) ==> (b >> 48u64) < 0xFFF9u64)
        by (bit_vector);
}

/// The double a Number stands for is a double value.
pub proof fn lemma_num_bits_double(v: u64)
    requires
        js::is_number(v),
    ensures
        js::is_double(js::num_bits(v)),
{
    lemma_number_cases(v);
    if js::is_int32(v) {
        let i = js::int32_of(v);
        super::numord::lemma_shape(i as int);
        lemma_finite_tag(js::f64_of_int(i as int));
    } else {
        lemma_double_facts(v);
    }
}

/// The `f64` operator of the int32 lowering `k` (0 add, 1 subtract, 2
/// multiply).
pub open spec fn fop_of(k: nat) -> lir::FBin {
    if k == 0 {
        lir::FBin::Add
    } else if k == 1 {
        lir::FBin::Sub
    } else {
        lir::FBin::Mul
    }
}

/// On operands that take the fast path the small-integer arithmetic is the
/// Number operation on the doubles they stand for.
pub proof fn lemma_arith_dbl(k: nat, va: u64, vb: u64)
    requires
        k <= 2,
        takes(va, vb),
    ensures
        super::arith::spec_arith(k, va, vb) == js::enc_double(
            number_op(fop_of(k), js::num_bits(va), js::num_bits(vb)),
        ),
{
}

/// Every instruction of [`super::lower::dbl_test`] and
/// [`super::lower::dbl_val`] is simple.
pub proof fn lemma_dbl_val_simple(f: lir::FBin)
    ensures
        super::run::all_simple(super::lower::dbl_val(f)),
        super::lower::dbl_val(f).len() == 15,
        super::run::all_simple(super::lower::dbl_test(1)),
        super::run::all_simple(super::lower::dbl_test(2)),
        super::lower::dbl_test(1).len() == 15,
        super::lower::dbl_test(2).len() == 15,
{
    let v = super::lower::dbl_val(f);
    assert(super::run::all_simple(v)) by {
        assert forall|i: int| 0 <= i < v.len() implies super::run::is_simple(#[trigger] v[i]) by {
            assert(0 <= i < 15);
        }
    }
    let t1 = super::lower::dbl_test(1);
    assert(super::run::all_simple(t1)) by {
        assert forall|i: int| 0 <= i < t1.len() implies super::run::is_simple(#[trigger] t1[i]) by {
            assert(0 <= i < 15);
        }
    }
    let t2 = super::lower::dbl_test(2);
    assert(super::run::all_simple(t2)) by {
        assert forall|i: int| 0 <= i < t2.len() implies super::run::is_simple(#[trigger] t2[i]) by {
            assert(0 <= i < 15);
        }
    }
}

/// Every instruction of [`super::lower::num_test`] and
/// [`super::lower::cvt_sel`] is simple.
pub proof fn lemma_num_simple()
    ensures
        super::run::all_simple(super::lower::num_test()),
        super::lower::num_test().len() == 56,
        super::run::all_simple(super::lower::cvt_sel(1)),
        super::run::all_simple(super::lower::cvt_sel(2)),
        super::lower::cvt_sel(1).len() == 12,
        super::lower::cvt_sel(2).len() == 12,
{
    let n = super::lower::num_test();
    assert(super::run::all_simple(n)) by {
        assert forall|i: int| 0 <= i < n.len() implies super::run::is_simple(#[trigger] n[i]) by {
            assert(0 <= i < 56);
        }
    }
    let c1 = super::lower::cvt_sel(1);
    assert(super::run::all_simple(c1)) by {
        assert forall|i: int| 0 <= i < c1.len() implies super::run::is_simple(#[trigger] c1[i]) by {
            assert(0 <= i < 12);
        }
    }
    let c2 = super::lower::cvt_sel(2);
    assert(super::run::all_simple(c2)) by {
        assert forall|i: int| 0 <= i < c2.len() implies super::run::is_simple(#[trigger] c2[i]) by {
            assert(0 <= i < 12);
        }
    }
}

/// The `i32` boolean operations on `bool_i32`s.
pub proof fn lemma_bool_ops(p: bool, q: bool)
    ensures
        lir::ibin32(lir::IBin::Or, lir::bool_i32(p), lir::bool_i32(q)) == lir::bool_i32(p || q),
        lir::ibin32(lir::IBin::And, lir::bool_i32(p), lir::bool_i32(q)) == lir::bool_i32(p && q),
        lir::bool_i32(lir::bool_i32(p) == 0) == lir::bool_i32(!p),
{
    assert((0u32 | 0u32) == 0u32 && (0u32 | 1u32) == 1u32 && (1u32 | 0u32) == 1u32 && (1u32 | 1u32)
        == 1u32) by (bit_vector);
    assert((0u32 & 0u32) == 0u32 && (0u32 & 1u32) == 0u32 && (1u32 & 0u32) == 0u32 && (1u32 & 1u32)
        == 1u32) by (bit_vector);
}

/// The int32 test of the word in scratch local `x`, as `bool_i32(is_int32)`.
pub proof fn lemma_exec_is_int(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(lay, super::lower::tag_test(x), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(lir::bool_i32(js::is_int32(v))))),
        ),
{
    super::trace::lemma_exec_tag_test(lay, st, x, v);
    super::trace::lemma_tag_test(v);
}

/// [`super::lower::num_test`] pushes whether the operands in scratch locals
/// 1 and 2 take the fast path.
#[verifier::rlimit(400)]
pub proof fn lemma_exec_num_test(lay: lir::Layout, st: lir::St, va: u64, vb: u64)
    requires
        st.locals.len() == nlocals(),
        st.locals[1] == lir::Val::I64(va),
        st.locals[2] == lir::Val::I64(vb),
    ensures
        super::run::exec(lay, super::lower::num_test(), st) == lir::Outcome::Normal(
            st.with_stack(st.stack.push(lir::Val::I32(lir::bool_i32(takes(va, vb))))),
        ),
{
    lemma_number_cases(va);
    lemma_number_cases(vb);
    let d1 = js::is_double(va);
    let d2 = js::is_double(vb);
    let i1 = js::is_int32(va);
    let i2 = js::is_int32(vb);
    let or1 = seq![lir::Instr::Bin(lir::BinOp::I32(lir::IBin::Or))];
    let or_and = seq![
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::Or)),
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And)),
    ];
    let tail = seq![
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And)),
        lir::Instr::Un(lir::UnOp::I32Eqz),
        lir::Instr::Bin(lir::BinOp::I32(lir::IBin::And)),
    ];
    let t1 = super::lower::dbl_test(1);
    let g1 = super::lower::tag_test(1);
    let t2 = super::lower::dbl_test(2);
    let g2 = super::lower::tag_test(2);
    let p1 = t1;
    let p2 = p1 + g1;
    let p3 = p2 + or1;
    let p4 = p3 + t2;
    let p5 = p4 + g2;
    let p6 = p5 + or_and;
    let p7 = p6 + g1;
    let p8 = p7 + g2;
    let p9 = p8 + tail;
    assert(super::lower::num_test() == p9);
    let b = st.stack;
    let mk = |sk: Seq<lir::Val>| st.with_stack(sk);
    let vd1 = lir::Val::I32(lir::bool_i32(d1));
    let vi1 = lir::Val::I32(lir::bool_i32(i1));
    let vd2 = lir::Val::I32(lir::bool_i32(d2));
    let vi2 = lir::Val::I32(lir::bool_i32(i2));
    let vn1 = lir::Val::I32(lir::bool_i32(d1 || i1));
    let vn2 = lir::Val::I32(lir::bool_i32(d2 || i2));
    let vn = lir::Val::I32(lir::bool_i32((d1 || i1) && (d2 || i2)));
    lemma_bool_ops(d1, i1);
    lemma_bool_ops(d2, i2);
    lemma_bool_ops(d1 || i1, d2 || i2);
    lemma_bool_ops(i1, i2);
    lemma_bool_ops((d1 || i1) && (d2 || i2), !(i1 && i2));
    // p1
    lemma_exec_dbl_test(lay, st, 1, va);
    let s1 = mk(b.push(vd1));
    // p2
    lemma_exec_is_int(lay, s1, 1, va);
    let s2 = mk(b.push(vd1).push(vi1));
    super::trace::lemma_exec_app(lay, p1, g1, st, s1);
    // p3
    reveal_with_fuel(super::run::exec, 4);
    let s3 = mk(b.push(vn1));
    assert(lir::below(s2.stack, 2) =~= b);
    assert(super::run::exec(lay, or1, s2) == lir::Outcome::Normal(s3));
    super::trace::lemma_exec_app(lay, p2, or1, st, s2);
    // p4
    lemma_exec_dbl_test(lay, s3, 2, vb);
    let s4 = mk(b.push(vn1).push(vd2));
    super::trace::lemma_exec_app(lay, p3, t2, st, s3);
    // p5
    lemma_exec_is_int(lay, s4, 2, vb);
    let s5 = mk(b.push(vn1).push(vd2).push(vi2));
    super::trace::lemma_exec_app(lay, p4, g2, st, s4);
    // p6
    let s5b = mk(b.push(vn1).push(vn2));
    let s6 = mk(b.push(vn));
    assert(lir::below(s5.stack, 2) =~= b.push(vn1));
    assert(lir::below(s5b.stack, 2) =~= b);
    assert(super::run::exec(lay, or_and, s5) == lir::Outcome::Normal(s6));
    super::trace::lemma_exec_app(lay, p5, or_and, st, s5);
    // p7, p8
    lemma_exec_is_int(lay, s6, 1, va);
    let s7 = mk(b.push(vn).push(vi1));
    super::trace::lemma_exec_app(lay, p6, g1, st, s6);
    lemma_exec_is_int(lay, s7, 2, vb);
    let s8 = mk(b.push(vn).push(vi1).push(vi2));
    super::trace::lemma_exec_app(lay, p7, g2, st, s7);
    // p9
    let vb12 = lir::Val::I32(lir::bool_i32(i1 && i2));
    let vnb = lir::Val::I32(lir::bool_i32(!(i1 && i2)));
    let s8b = mk(b.push(vn).push(vb12));
    let s8c = mk(b.push(vn).push(vnb));
    let s9 = mk(b.push(lir::Val::I32(lir::bool_i32(takes(va, vb)))));
    assert(lir::below(s8.stack, 2) =~= b.push(vn));
    assert(lir::below(s8b.stack, 1) =~= b.push(vn));
    assert(lir::below(s8c.stack, 2) =~= b);
    assert(super::run::exec(lay, tail, s8) == lir::Outcome::Normal(s9));
    super::trace::lemma_exec_app(lay, p8, tail, st, s8);
}

/// LIR's conversion of the word in a scratch local: the converted payload
/// if it is an int32, else the word.
pub open spec fn cvt_val(v: u64) -> u64 {
    if js::is_int32(v) {
        lir::f64_of_int(lir::signed_of(32, ((v & 0xFFFF_FFFF) as u32) as int))
    } else {
        v
    }
}

/// Under [`cvt_is_number`], the conversion of a Number is the double it
/// stands for.
pub proof fn lemma_cvt_val(v: u64)
    requires
        js::is_number(v),
        cvt_is_number(),
    ensures
        cvt_val(v) == js::num_bits(v),
{
    if js::is_int32(v) {
        let x = (v & 0xFFFF_FFFF) as u32;
        assert(lir::f64_of_int(lir::signed_of(32, x as int)) == js::i32_to_f64(x as i32));
    } else {
        lemma_number_cases(v);
        lemma_double_facts(v);
    }
}

/// [`super::lower::cvt_sel`] replaces the word in scratch local `x` by
/// [`cvt_val`] of it.
#[verifier::rlimit(300)]
pub proof fn lemma_exec_cvt_sel(lay: lir::Layout, st: lir::St, x: nat, v: u64)
    requires
        x < st.locals.len(),
        st.locals[x as int] == lir::Val::I64(v),
    ensures
        super::run::exec(lay, super::lower::cvt_sel(x), st) == lir::Outcome::Normal(
            lir::St { stack: st.stack, locals: st.locals.update(x as int, lir::Val::I64(cvt_val(v))), mem: st.mem },
        ),
{
    let lo = (v & 0xFFFF_FFFF) as u32;
    let c = lir::f64_of_int(lir::signed_of(32, lo as int));
    let p1 = seq![
        lir::Instr::LocalGet(x),
        lir::Instr::Un(lir::UnOp::I32WrapI64),
        lir::Instr::Un(lir::UnOp::F64ConvertI32S),
        lir::Instr::Un(lir::UnOp::I64ReinterpretF64),
        lir::Instr::LocalGet(x),
    ];
    let g = super::lower::tag_test(x);
    let p3 = seq![lir::Instr::Select, lir::Instr::LocalSet(x)];
    assert(super::lower::cvt_sel(x) == p1 + g + p3);
    let b = st.stack;
    reveal_with_fuel(super::run::exec, 6);
    let a1 = st.with_stack(b.push(lir::Val::I64(v)));
    let a2 = st.with_stack(b.push(lir::Val::I32(lo)));
    let a3 = st.with_stack(b.push(lir::Val::F64(c)));
    let a4 = st.with_stack(b.push(lir::Val::I64(c)));
    let a5 = st.with_stack(b.push(lir::Val::I64(c)).push(lir::Val::I64(v)));
    assert(lir::below(a1.stack, 1) =~= b);
    assert(lir::below(a2.stack, 1) =~= b);
    assert(lir::below(a3.stack, 1) =~= b);
    assert(super::run::exec(lay, p1, st) == lir::Outcome::Normal(a5));
    lemma_exec_is_int(lay, a5, x, v);
    let t = lir::bool_i32(js::is_int32(v));
    let a6 = st.with_stack(b.push(lir::Val::I64(c)).push(lir::Val::I64(v)).push(lir::Val::I32(t)));
    super::trace::lemma_exec_app(lay, p1, g, st, a5);
    reveal_with_fuel(super::run::exec, 3);
    let a7 = st.with_stack(b.push(lir::Val::I64(cvt_val(v))));
    assert(lir::below(a6.stack, 3) =~= b);
    let out = lir::St { stack: b, locals: st.locals.update(x as int, lir::Val::I64(cvt_val(v))), mem: st.mem };
    assert(a7.stack.drop_last() =~= b);
    assert(super::run::exec(lay, p3, a6) == lir::Outcome::Normal(out));
    super::trace::lemma_exec_app(lay, p1 + g, p3, st, a6);
}

/// [`super::lower::dbl_val`] pushes the encoded value of the `f64` operator
/// stored by the fast path, and the state it ends in.
pub open spec fn dbl_out(lay: lir::Layout, s: js::State, st2: lir::St, f: lir::FBin, dst: nat, xa: u64, xb: u64) -> lir::St {
    let r = lir::fbin(f, xa, xb);
    lir::St {
        stack: st2.stack,
        locals: st2.locals.update(3, lir::Val::I64(r)),
        mem: lir::write_le(st2.mem, slot_addr(lay, (s.fp + reg_off(dst) / 8) as int), js::enc_double(r) as nat, 8),
    }
}

/// The store of the fast path: from the doubles `xa` and `xb` in scratch
/// locals 1 and 2, the encoded result is stored in `dst`, and the state is
/// related to the fast step's.
#[verifier::rlimit(200)]
pub proof fn lemma_dbl_store(
    op: js::Op,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st2: lir::St,
    f: lir::FBin,
    dst: nat,
    xa: u64,
    xb: u64,
)
    requires
        js::state_wf(s),
        js::reg_ok(js::cur_code(s), dst),
        js::fast_path(s, op),
        js::fast_step(s, op) == js::next(js::set_reg(s, dst, js::enc_double(number_op(f, xa, xb)))),
        rel(lay, s, st2),
        st2.stack == Seq::<lir::Val>::empty(),
        st2.locals[1] == lir::Val::I64(xa),
        st2.locals[2] == lir::Val::I64(xb),
        js::is_double(xa),
        js::is_double(xb),
        fp_is_number(),
    ensures
        super::run::all_simple(super::lower::store_ins(reg_off(dst), super::lower::dbl_val(f))),
        super::lower::store_ins(reg_off(dst), super::lower::dbl_val(f)).len() == 20,
        super::run::exec(lay, super::lower::store_ins(reg_off(dst), super::lower::dbl_val(f)), st2)
            == lir::Outcome::Normal(dbl_out(lay, s, st2, f, dst, xa, xb)),
        outcome_refines(lay, s, op, lbl, lir::Outcome::Normal(dbl_out(lay, s, st2, f, dst, xa, xb))),
{
    let r = lir::fbin(f, xa, xb);
    let v = js::enc_double(r);
    assert(v == js::enc_double(number_op(f, xa, xb)));
    super::proofs::lemma_reg_slot_ok(s, dst);
    let off = reg_off(dst);
    let sa = st2.with_stack(st2.stack.push(lir::Val::I64((8 * s.fp + off) as u64)));
    lemma_exec_dbl_val(lay, sa, f, xa, xb);
    let mid = lir::St {
        stack: sa.stack.push(lir::Val::I64(v)),
        locals: sa.locals.update(3, lir::Val::I64(r)),
        mem: sa.mem,
    };
    super::trace::lemma_locals_set(s, st2.locals, 3, r);
    super::frame::lemma_exec_store(lay, s, st2, off, super::lower::dbl_val(f), v, mid);
    let j = (s.fp + off / 8) as int;
    let st6 = dbl_out(lay, s, st2, f, dst, xa, xb);
    lemma_dbl_val_simple(f);
    super::proofs::lemma_blocks_simple(off, 0);
    super::intops::lemma_simple_concat(super::lower::addr_ins(off), super::lower::dbl_val(f));
    super::intops::lemma_simple_concat(
        super::lower::addr_ins(off) + super::lower::dbl_val(f),
        seq![lir::Instr::Store { region: 0, ty: lir::Ty::I64 }],
    );
    let s2 = js::fast_step(s, op);
    assert(s2.region == s.region.update(j, v));
    assert(s2 == js::State { pc: s.pc + 1, ..js::State { region: s.region.update(j, v), ..s } });
    super::proofs::lemma_rel_pc(lay, js::State { region: s.region.update(j, v), ..s }, st6, s.pc + 1);
}

/// The fast path's `then` arm: convert an int32 operand, store the encoded
/// result in `dst` and branch out of the op's block. The state it branches
/// with is related to the fast step's.
#[verifier::rlimit(300)]
pub proof fn lemma_dbl_arm(
    op: js::Op,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st2: lir::St,
    fuel: nat,
    f: lir::FBin,
    dst: nat,
    a: nat,
    b: nat,
)
    requires
        dbl_ctx(op, s, f, dst, a, b),
        js::state_wf(s),
        rel(lay, s, st2),
        st2.stack == Seq::<lir::Val>::empty(),
        st2.locals[1] == lir::Val::I64(js::reg(s, a)),
        st2.locals[2] == lir::Val::I64(js::reg(s, b)),
        takes(js::reg(s, a), js::reg(s, b)),
        fp_is_number(),
        cvt_is_number(),
        fuel >= 50,
    ensures
        match lir::eval(
            lay,
            super::run::chain(
                (super::lower::cvt_sel(1) + super::lower::cvt_sel(2) + super::lower::store_ins(
                    reg_off(dst),
                    super::lower::dbl_val(f),
                )).push(lir::Instr::Br(1)),
            ),
            st2,
            fuel,
        ) {
            lir::Outcome::Branch(n, st6) => n == 1 && outcome_refines(lay, s, op, lbl, lir::Outcome::Normal(st6)),
            _ => false,
        },
{
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    let xa = js::num_bits(va);
    let xb = js::num_bits(vb);
    lemma_cvt_val(va);
    lemma_cvt_val(vb);
    lemma_num_bits_double(va);
    lemma_num_bits_double(vb);
    lemma_num_simple();
    let c1 = super::lower::cvt_sel(1);
    let c2 = super::lower::cvt_sel(2);
    let sto = super::lower::store_ins(reg_off(dst), super::lower::dbl_val(f));
    lemma_exec_cvt_sel(lay, st2, 1, va);
    let sa = lir::St { stack: st2.stack, locals: st2.locals.update(1, lir::Val::I64(xa)), mem: st2.mem };
    lemma_exec_cvt_sel(lay, sa, 2, vb);
    let sb = lir::St { stack: st2.stack, locals: sa.locals.update(2, lir::Val::I64(xb)), mem: st2.mem };
    super::trace::lemma_exec_app(lay, c1, c2, st2, sa);
    super::trace::lemma_locals_set(s, st2.locals, 1, xa);
    super::trace::lemma_locals_set(s, sa.locals, 2, xb);
    assert(rel(lay, s, sb));
    lemma_dbl_store(op, lbl, lay, s, sb, f, dst, xa, xb);
    let st6 = dbl_out(lay, s, sb, f, dst, xa, xb);
    super::trace::lemma_exec_app(lay, c1 + c2, sto, st2, sb);
    let ins = c1 + c2 + sto;
    super::intops::lemma_simple_concat(c1, c2);
    super::intops::lemma_simple_concat(c1 + c2, sto);
    assert(ins.len() == 44);
    super::run::lemma_chain_last(lay, ins, lir::Instr::Br(1), st2, fuel);
    reveal_with_fuel(lir::eval, 2);
    assert(lir::eval(lay, lir::Instr::Br(1), st6, (fuel - 44) as nat) == lir::Outcome::Branch(1, st6));
}

/// The straight-line part of [`super::lower::dbl_try`], before its `if`.
pub open spec fn dbl_pre(a: nat, b: nat) -> Seq<lir::Instr> {
    super::lower::operands_ins(a, b) + super::lower::num_test()
}

/// The straight-line part loads the operands and pushes whether they take
/// the fast path.
#[verifier::rlimit(200)]
pub proof fn lemma_exec_dbl_pre(lay: lir::Layout, s: js::State, st: lir::St, a: nat, b: nat)
    requires
        rel(lay, s, st),
        st.stack == Seq::<lir::Val>::empty(),
        js::state_wf(s),
        js::reg_ok(js::cur_code(s), a),
        js::reg_ok(js::cur_code(s), b),
    ensures
        ({
            let va = js::reg(s, a);
            let vb = js::reg(s, b);
            let st2 = dbl_st(st, va, vb);
            &&& super::run::all_simple(dbl_pre(a, b))
            &&& dbl_pre(a, b).len() == 68
            &&& super::run::exec(lay, dbl_pre(a, b), st) == lir::Outcome::Normal(
                st2.with_stack(seq![lir::Val::I32(lir::bool_i32(takes(va, vb)))]),
            )
            &&& rel(lay, s, st2)
        }),
{
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    let st2 = dbl_st(st, va, vb);
    super::intops::lemma_arith_blocks_simple(0, a, b, 0);
    lemma_num_simple();
    let ops = super::lower::operands_ins(a, b);
    assert(super::run::all_simple(ops)) by {
        assert forall|i: int| 0 <= i < ops.len() implies super::run::is_simple(#[trigger] ops[i]) by {
            assert((ops + super::lower::guard1_ins())[i] == ops[i]);
        }
    }
    assert(ops.len() == 12);
    super::intops::lemma_simple_concat(ops, super::lower::num_test());
    super::trace::lemma_operands_trace(lay, s, st, a, b);
    assert(st2.locals.len() == nlocals());
    assert(st2.locals[1] == lir::Val::I64(va));
    assert(st2.locals[2] == lir::Val::I64(vb));
    lemma_exec_num_test(lay, st2, va, vb);
    assert(Seq::<lir::Val>::empty().push(lir::Val::I32(lir::bool_i32(takes(va, vb)))) =~= seq![
        lir::Val::I32(lir::bool_i32(takes(va, vb))),
    ]);
    super::trace::lemma_exec_app(lay, ops, super::lower::num_test(), st, st2);
}

/// The fast path ([`super::lower::dbl_try`]): on operands that take it, it
/// branches out of the op's block with the fast step's state; otherwise it
/// completes normally with the operands loaded.
#[verifier::rlimit(300)]
pub proof fn lemma_dbl_try(
    op: js::Op,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
    f: lir::FBin,
    dst: nat,
    a: nat,
    b: nat,
)
    requires
        dbl_ctx(op, s, f, dst, a, b),
        js::state_wf(s),
        rel(lay, s, st),
        st.stack == Seq::<lir::Val>::empty(),
        fp_is_number(),
        cvt_is_number(),
        fuel >= 120,
    ensures
        ({
            let va = js::reg(s, a);
            let vb = js::reg(s, b);
            let o = lir::eval(lay, super::lower::dbl_try(f, dst, a, b), st, fuel);
            if takes(va, vb) {
                match o {
                    lir::Outcome::Branch(n, st6) => n == 0 && outcome_refines(
                        lay,
                        s,
                        op,
                        lbl,
                        lir::Outcome::Normal(st6),
                    ),
                    _ => false,
                }
            } else {
                &&& o == lir::Outcome::Normal(dbl_st(st, va, vb))
                &&& rel(lay, s, dbl_st(st, va, vb))
            }
        }),
{
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    let st2 = dbl_st(st, va, vb);
    let arm = super::run::chain(
        (super::lower::cvt_sel(1) + super::lower::cvt_sel(2) + super::lower::store_ins(
            reg_off(dst),
            super::lower::dbl_val(f),
        )).push(lir::Instr::Br(1)),
    );
    let if_ = lir::Instr::If(super::lower::bt0(), Box::new(arm), Box::new(lir::Instr::Nop));
    let ins = dbl_pre(a, b);
    assert(super::lower::operands_ins(a, b) + super::lower::num_test() + seq![if_] =~= ins.push(if_));
    lemma_exec_dbl_pre(lay, s, st, a, b);
    super::run::lemma_chain_last(lay, ins, if_, st, fuel);
    let g = lir::bool_i32(takes(va, vb));
    let st3 = st2.with_stack(seq![lir::Val::I32(g)]);
    let f1 = (fuel - 68) as nat;
    assert(lir::below(st3.stack, 1) =~= Seq::<lir::Val>::empty());
    assert(lir::top(Seq::<lir::Val>::empty(), 0) =~= Seq::<lir::Val>::empty());
    assert(lir::below(Seq::<lir::Val>::empty(), 0) =~= Seq::<lir::Val>::empty());
    assert(st3.with_stack(Seq::<lir::Val>::empty()) == st2);
    assert(st2.with_stack(Seq::<lir::Val>::empty()) == st2);
    reveal_with_fuel(lir::eval, 3);
    if g != 0 {
        assert(takes(va, vb));
        lemma_dbl_arm(op, lbl, lay, s, st2, (f1 - 2) as nat, f, dst, a, b);
    } else {
        assert(Seq::<lir::Val>::empty() + Seq::<lir::Val>::empty() =~= Seq::<lir::Val>::empty());
    }
}

/// An op lowered with the fast path ([`super::lower::lower_dbl`]) refines
/// `step`, given that its `rest` does from the state after the operands are
/// loaded, when they do not take the fast path.
#[verifier::rlimit(200)]
pub proof fn lemma_dbl_op(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
    f: lir::FBin,
    dst: nat,
    a: nat,
    b: nat,
    rest: lir::Instr,
)
    requires
        super::proofs::pre(c, op, pc, lay, s, st, fuel),
        fp_is_number(),
        cvt_is_number(),
        dbl_ctx(op, s, f, dst, a, b),
        super::lower::lower(c, op, pc, lbl) == super::lower::lower_dbl(f, dst, a, b, rest),
        !takes(js::reg(s, a), js::reg(s, b)) ==> outcome_refines(
            lay,
            s,
            op,
            lbl,
            lir::eval(lay, rest, dbl_st(st, js::reg(s, a), js::reg(s, b)), (fuel - 2) as nat),
        ),
    ensures
        outcome_refines(lay, s, op, lbl, lir::eval(lay, super::lower::lower(c, op, pc, lbl), st, fuel)),
{
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    let st2 = dbl_st(st, va, vb);
    lemma_dbl_try(op, lbl, lay, s, st, (fuel - 2) as nat, f, dst, a, b);
    assert(lir::top(Seq::<lir::Val>::empty(), 0) =~= Seq::<lir::Val>::empty());
    assert(lir::below(Seq::<lir::Val>::empty(), 0) =~= Seq::<lir::Val>::empty());
    assert(st.with_stack(Seq::<lir::Val>::empty()) == st);
    reveal_with_fuel(lir::eval, 2);
    let o = lir::eval(lay, super::lower::dbl_try(f, dst, a, b), st, (fuel - 2) as nat);
    if takes(va, vb) {
        match o {
            lir::Outcome::Branch(n, st6) => {
                assert(lir::top(st6.stack, 0) =~= Seq::<lir::Val>::empty());
                assert(Seq::<lir::Val>::empty() + Seq::<lir::Val>::empty() =~= Seq::<lir::Val>::empty());
                assert(st6.with_stack(Seq::<lir::Val>::empty()) == st6);
            },
            _ => {},
        }
    } else {
        let o2 = lir::eval(lay, rest, st2, (fuel - 2) as nat);
        match o2 {
            lir::Outcome::Normal(s3) => {
                assert(Seq::<lir::Val>::empty() + s3.stack =~= s3.stack);
                assert(s3.with_stack(s3.stack) == s3);
            },
            _ => {},
        }
    }
}

/// `Add`, `Sub` or `Mul`: the fast path, then the int32 lowering.
pub proof fn lemma_dbl_arith(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
    k: nat,
    dst: nat,
    a: nat,
    b: nat,
)
    requires
        super::proofs::pre(c, op, pc, lay, s, st, fuel),
        fp_is_number(),
        cvt_is_number(),
        super::intops::arith_ctx(op, s, k, dst, a, b),
        super::lower::lower(c, op, pc, lbl) == super::lower::lower_dbl(
            fop_of(k),
            dst,
            a,
            b,
            super::lower::lower_arith(k, dst, a, b, js::op_handler(op), pc),
        ),
    ensures
        outcome_refines(lay, s, op, lbl, lir::eval(lay, super::lower::lower(c, op, pc, lbl), st, fuel)),
{
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    if takes(va, vb) {
        lemma_arith_dbl(k, va, vb);
    }
    assert(dbl_ctx(op, s, fop_of(k), dst, a, b));
    if !takes(va, vb) {
        super::trace::lemma_operands_trace(lay, s, st, a, b);
        let st2 = dbl_st(st, va, vb);
        assert(super::proofs::pre(c, op, pc, lay, s, st2, ((fuel - 2) as nat + 2) as nat));
        super::intops::lemma_arith_op(c, op, pc, lbl, lay, s, st2, (fuel - 2) as nat, k, dst, a, b);
    }
    lemma_dbl_op(
        c,
        op,
        pc,
        lbl,
        lay,
        s,
        st,
        fuel,
        fop_of(k),
        dst,
        a,
        b,
        super::lower::lower_arith(k, dst, a, b, js::op_handler(op), pc),
    );
}

/// `Div`: the fast path, then the handler exit.
pub proof fn lemma_dbl_div(
    c: js::Code,
    op: js::Op,
    pc: nat,
    lbl: nat,
    lay: lir::Layout,
    s: js::State,
    st: lir::St,
    fuel: nat,
    dst: nat,
    a: nat,
    b: nat,
)
    requires
        super::proofs::pre(c, op, pc, lay, s, st, fuel),
        fp_is_number(),
        cvt_is_number(),
        op == (js::Op::Div { dst, a, b }),
    ensures
        outcome_refines(lay, s, op, lbl, lir::eval(lay, super::lower::lower(c, op, pc, lbl), st, fuel)),
{
    super::proofs::lemma_state_facts(s);
    let cc = js::cur_code(s);
    assert(js::op_wf(cc, op));
    let va = js::reg(s, a);
    let vb = js::reg(s, b);
    assert(dbl_ctx(op, s, lir::FBin::Div, dst, a, b));
    let rest = super::run::chain(super::lower::exit_ins(js::op_handler(op), pc));
    if !takes(va, vb) {
        super::trace::lemma_operands_trace(lay, s, st, a, b);
        super::intops::lemma_exit_chain(op, pc, lay, s, dbl_st(st, va, vb), (fuel - 2) as nat);
    }
    lemma_dbl_op(c, op, pc, lbl, lay, s, st, fuel, lir::FBin::Div, dst, a, b, rest);
}

} // verus!
