//! The middle of the `f64` arithmetic templates ([`crate::templates::fp_mid`]):
//! as [`crate::mid`], with the result the processor's `f64` operation.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// `movq xmm0, rax; movq xmm1, rcx; <op>sd xmm0, xmm1; movq rax, xmm0`
/// leaves the processor's `f64` operation on the bits in `rax` and `rcx`
/// (`clazel-x64`'s `dp_sse_add_sub_mul_div`) in `rax`.
#[verifier::rlimit(400)]
pub proof fn lemma_mid_fp(cu: spec_fn(nat) -> nat, s: x64::State, o: lir::FBin, x: u64, y: u64)
    requires
        x64::wf(s),
        s.rgf[0] == x,
        s.rgf[1] == y,
        x64::canonical(s.rip + code_len(super::templates::fp_mid(o))),
    ensures
        run_seq(cu, s, super::templates::fp_mid(o)) is Some,
        super::alu::mid_post(
            s,
            run_seq(cu, s, super::templates::fp_mid(o)).unwrap(),
            rax(),
            x64::dp_sse_add_sub_mul_div(super::templates::fp_op_of(o), x, y) as nat,
            code_len(super::templates::fp_mid(o)),
        ),
{
    super::memlemmas::lemma_p2_consts();
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 128);
    let i1 = x64::Instr::MovqToXmm { dst: 0, src: rax() };
    let i2 = x64::Instr::MovqToXmm { dst: 1, src: rcx() };
    let i3 = x64::Instr::FpArith {
        fop: super::templates::fp_op_of(o),
        dst: 0,
        xsrc: x64::XmmSrc::Reg(1),
    };
    let i4 = x64::Instr::MovqFromXmm { dst: rax(), src: 0 };
    super::runseq::lemma_len4(i1, i2, i3, i4);
    assert(super::templates::fp_mid(o) == seq![i1, i2, i3, i4]);
    let e1 = s.rip + x64::instr_len(i1);
    let e2 = e1 + x64::instr_len(i2);
    let e3 = e2 + x64::instr_len(i3);
    let e4 = e3 + x64::instr_len(i4);
    super::mid::lemma_rip_between(s, e1, e4);
    super::mid::lemma_rip_between(s, e2, e4);
    super::mid::lemma_rip_between(s, e3, e4);
    // movq xmm0, rax
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, x64::p2(128) as nat);
    assert(x64::loghead(128, x as int) == x as int);
    let s1 = x64::State { xmm: s.xmm.update(0, x as u128), rip: e1, ..s };
    assert(x64::step(cu, s, i1) == Some(s1));
    super::mid::lemma_wf_from(s, s1);
    // movq xmm1, rcx
    vstd::arithmetic::div_mod::lemma_small_mod(y as nat, x64::p2(128) as nat);
    assert(x64::loghead(128, y as int) == y as int);
    let s2 = x64::State { xmm: s1.xmm.update(1, y as u128), rip: e2, ..s1 };
    assert(x64::step(cu, s1, i2) == Some(s2));
    super::mid::lemma_wf_from(s, s2);
    // <op>sd xmm0, xmm1
    assert(x64::xmmi_size8(s2, 0) == x as int);
    assert(x64::xmmi_size8(s2, 1) == y as int);
    let r = x64::dp_sse_add_sub_mul_div(super::templates::fp_op_of(o), x, y);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, x64::p2(64) as nat);
    assert(x64::loghead(64, r as int) == r as int);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, x64::p2(64) as nat);
    assert((x as int) % x64::p2(64) == x as int);
    let s3 = x64::State { xmm: s2.xmm.update(0, r as u128), rip: e3, ..s2 };
    assert(x64::set_xmmi_size8(s2, 0, r as int).xmm =~= s3.xmm);
    assert(x64::step(cu, s2, i3) == Some(s3));
    super::mid::lemma_wf_from(s, s3);
    // movq rax, xmm0
    assert(x64::xmmi_size8(s3, 0) == r as int);
    let s4 = x64::State { rgf: s3.rgf.update(0, r), rip: e4, ..s3 };
    assert(x64::step(cu, s3, i4) == Some(s4));
    let f = super::runseq::stepper(cu);
    super::runseq::lemma_gen4(f, s, i1, i2, i3, i4, s1, s2, s3, s4);
    super::runseq::lemma_run_seq_is_gen(cu, s, seq![i1, i2, i3, i4]);
}

/// `cvtsi2sd xmm0, eax; movq rax, xmm0` leaves the processor's conversion
/// of the `i32` in the low half of `rax` ([`cvt_hw`]) in `rax`.
#[verifier::rlimit(400)]
pub proof fn lemma_mid_cvt(cu: spec_fn(nat) -> nat, s: x64::State, x: u32)
    requires
        x64::wf(s),
        s.rgf[0] == x as u64,
        x64::canonical(s.rip + code_len(super::templates::cvt_mid())),
    ensures
        run_seq(cu, s, super::templates::cvt_mid()) is Some,
        super::alu::mid_post(
            s,
            run_seq(cu, s, super::templates::cvt_mid()).unwrap(),
            rax(),
            cvt_hw(x) as nat,
            code_len(super::templates::cvt_mid()),
        ),
{
    super::memlemmas::lemma_p2_consts();
    let i1 = x64::Instr::Cvtsi2sd { sz: x64::Size::W32, dst: 0, src: rax() };
    let i2 = x64::Instr::MovqFromXmm { dst: rax(), src: 0 };
    super::runseq::lemma_len2(i1, i2);
    assert(super::templates::cvt_mid() == seq![i1, i2]);
    let e1 = s.rip + x64::instr_len(i1);
    let e2 = e1 + x64::instr_len(i2);
    super::mid::lemma_rip_between(s, e1, e2);
    // cvtsi2sd xmm0, eax
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, x64::p2(64) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, x64::p2(32) as nat);
    assert(x64::rr64(s, 0) == x as int);
    assert(x64::rr32(s, 0) == x as int);
    assert(x64::rgfi_size(s, x64::Size::W32, 0) == x as int);
    assert(x64::nbits(x64::Size::W32) == 32);
    let r = cvt_hw(x);
    assert(r == x64::dp_sse_cvt_int_to_fp(x64::logext(32, x as int)));
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, x64::p2(64) as nat);
    assert(x64::loghead(64, r as int) == r as int);
    let s1 = x64::set_xmmi_size8(s, 0, r as int);
    assert(x64::step(cu, s, i1) == Some(x64::State { rip: e1, ..s1 }));
    let s1 = x64::State { rip: e1, ..s1 };
    super::mid::lemma_wf_from(s, s1);
    // movq rax, xmm0
    assert(x64::xmmi_size8(s1, 0) == r as int);
    let s2 = x64::State { rgf: s1.rgf.update(0, r), rip: e2, ..s1 };
    assert(x64::step(cu, s1, i2) == Some(s2));
    let f = super::runseq::stepper(cu);
    super::runseq::lemma_gen2(f, s, i1, i2, s1, s2);
    super::runseq::lemma_run_seq_is_gen(cu, s, seq![i1, i2]);
}

} // verus!
