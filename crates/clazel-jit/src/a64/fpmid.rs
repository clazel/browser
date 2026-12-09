//! The middle of the `f64` arithmetic templates ([`super::templates::fp_mid`]):
//! as [`super::mid`], with the result the processor's `f64` operation
//! ([`super::spec::fp_hw`]).

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// `fmov d0, x0; fmov d1, x1; <op> d0, d0, d1; fmov x0, d0` leaves the
/// processor's `f64` operation on the bits in `x0` and `x1` in `x0`.
#[verifier::rlimit(400)]
pub proof fn lemma_mid_fp(s: isa::State, o: lir::FBin, x: u64, y: u64)
    requires
        isa::wf(s),
        s.r[0] == x,
        s.r[1] == y,
        s.pc as int + 16 < 0x1_0000_0000_0000_0000,
    ensures
        run_seq(s, super::templates::fp_mid(o)) is Some,
        super::mid::mid_post(
            s,
            run_seq(s, super::templates::fp_mid(o)).unwrap(),
            0,
            fp_hw(o, x, y) as nat,
            16,
        ),
{
    super::memlemmas::lemma_p2_consts();
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 128);
    let i1 = isa::Instr::FMovGen { to_fp: true, d: 0, n: x0() };
    let i2 = isa::Instr::FMovGen { to_fp: true, d: 1, n: x1() };
    let i3 = super::templates::fp_instr(o);
    let i4 = isa::Instr::FMovGen { to_fp: false, d: x0(), n: 0 };
    assert(super::templates::fp_mid(o) == seq![i1, i2, i3, i4]);
    let r = fp_hw(o, x, y);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, isa::p2(64) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(y as nat, isa::p2(64) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, isa::p2(64) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, isa::p2(128) as nat);
    super::alu::lemma_pc4(s.pc);
    super::alu::lemma_pc4((s.pc + 4) as u64);
    super::alu::lemma_pc4((s.pc + 8) as u64);
    super::alu::lemma_pc4((s.pc + 12) as u64);
    // fmov d0, x0
    assert(isa::x_read(s, 0, 64) == x as int);
    let s1 = isa::State { vreg: s.vreg.update(0, x as u128), pc: (s.pc + 4) as u64, ..s };
    assert(isa::step(s, i1) == Some(s1));
    // fmov d1, x1
    assert(isa::x_read(s1, 1, 64) == y as int);
    let s2 = isa::State { vreg: s1.vreg.update(1, y as u128), pc: (s.pc + 8) as u64, ..s1 };
    assert(isa::step(s1, i2) == Some(s2));
    // <op> d0, d0, d1
    assert(isa::v_read(s2, 0, 64) == x as int);
    assert(isa::v_read(s2, 1, 64) == y as int);
    let s3 = isa::State { vreg: s2.vreg.update(0, r as u128), pc: (s.pc + 12) as u64, ..s2 };
    assert(isa::step(s2, i3) == Some(s3));
    // fmov x0, d0
    assert(isa::v_read(s3, 0, 64) == r as int);
    let s4 = isa::State { r: s3.r.update(0, r), pc: (s.pc + 16) as u64, ..s3 };
    assert(isa::step(s3, i4) == Some(s4));
    super::runseq::run4(s, i1, i2, i3, i4, s1, s2, s3, s4);
}

/// `scvtf d0, w0; fmov x0, d0` leaves the processor's conversion of the
/// `i32` in `w0` ([`cvt_hw`]) in `x0`.
#[verifier::rlimit(400)]
pub proof fn lemma_mid_cvt(s: isa::State, x: u32)
    requires
        isa::wf(s),
        s.r[0] == x as u64,
        s.pc as int + 8 < 0x1_0000_0000_0000_0000,
    ensures
        run_seq(s, super::templates::cvt_mid()) is Some,
        super::mid::mid_post(s, run_seq(s, super::templates::cvt_mid()).unwrap(), 0, cvt_hw(x) as nat, 8),
{
    super::memlemmas::lemma_p2_consts();
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 128);
    let i1 = isa::Instr::Scvtf { sf: isa::Width::W32, d: 0, n: x0() };
    let i2 = isa::Instr::FMovGen { to_fp: false, d: x0(), n: 0 };
    assert(super::templates::cvt_mid() == seq![i1, i2]);
    let r = cvt_hw(x);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, isa::p2(32) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, isa::p2(64) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(r as nat, isa::p2(128) as nat);
    super::alu::lemma_pc4(s.pc);
    super::alu::lemma_pc4((s.pc + 4) as u64);
    // scvtf d0, w0
    assert(isa::datasize(isa::Width::W32) == 32);
    assert(isa::x_read(s, 0, 32) == x as int);
    let s1 = isa::State { vreg: s.vreg.update(0, r as u128), pc: (s.pc + 4) as u64, ..s };
    assert(isa::step(s, i1) == Some(s1));
    // fmov x0, d0
    assert(isa::v_read(s1, 0, 64) == r as int);
    let s2 = isa::State { r: s1.r.update(0, r), pc: (s.pc + 8) as u64, ..s1 };
    assert(isa::step(s1, i2) == Some(s2));
    super::runseq::run2(s, i1, i2, s1, s2);
}

} // verus!
