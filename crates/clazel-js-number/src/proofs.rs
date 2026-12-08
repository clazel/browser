//! Kani harnesses. Compiled only under `cargo kani`.
//!
//! They prove, for every value of the inputs within the stated bounds
//! (symbolic, not sampled), that the functions named never panic, never
//! overflow (the crate is built with overflow checks, so an overflowing
//! operation is a failed assertion), and never index out of bounds; and,
//! where an oracle is cheap, that the answer is right.
//!
//! # How the whole is covered: steps, and loops of steps
//!
//! A harness over a whole conversion does not finish in CBMC (the loops run
//! once per bit, digit or limb of a big integer: `divrem` on one limb did
//! not finish in 12 minutes, Ryū's `d2d_with` in 400 s). So the code is cut
//! into **steps**, and every loop is a loop of one step, written so that:
//!
//! - each step has a harness over **every state** of the right type (any
//!   limbs, any counters, any flags), not only the states a short run
//!   reaches; so the step is total wherever the loop is, after any number of
//!   iterations;
//! - where a loop's termination rests on its step, the harness checks the
//!   step's measure falls (`shorten_steps_are_total_and_decrease`); the other
//!   loops are over an iterator or a counter that falls by a constant;
//! - what joins the steps (the code between the loops) is straight-line code
//!   with checked or saturating arithmetic and `get` for every access, which
//!   the workspace lints (`arithmetic_side_effects`, `indexing_slicing`,
//!   `unwrap_used`, `panic`) enforce at compile time.
//!
//! The joins themselves are not run by Kani: that is the argument above, and
//! the differential tests run them (`tests/differential.rs`, every `f32`
//! widened, 300 000 random doubles, 400 000 random decimal strings;
//! `tests/bigint.rs`; `tests/fixed.rs`).
//!
//! # `FixedBig<N>`, the array-backed big integer of the Number conversions
//!
//! `FixedBig<N>` (`fixed.rs`) holds `N` limbs in an array and the count in
//! use; an operation whose result needs more limbs drops them and sets a
//! `lost` flag, so every operation is total at every `N`. The harnesses run
//! it at `N` = 1, 2 and 3, not at the real sizes (64 limbs for StringToNumber's
//! exact path, 32 for the formatters and tables: they were sized by argument
//! and by measurement, see `fixed.rs`). The code is the same generic code at
//! every `N`: every limb access is a `get`, `take` or `zip`, and `N` appears
//! only as the array length and in `min(N)`, so what is shown at `N` = 2 or 3
//! for totality holds at `N` = 64. That is an argument, not a Kani result, and
//! the differential tests (`tests/fixed.rs` against `u128` with `N` = 2,
//! `tests/differential.rs` at the real sizes) are the evidence behind it.
//!
//! Proven on symbolic contents, each keeping the representation invariant
//! (`FixedBig::invariant`: `len <= N`, limbs from `len` on zero, top limb
//! nonzero):
//!
//! - `from_u128`, `low_u128`, `bit_len`, `bit` against `u128` (`N` = 2);
//!   `cmp_big` is `u128` order;
//! - `add_small`, `add_assign` against `u128` addition, and `lost` exactly on
//!   carry out; `sub_assign` against saturating `u128` subtraction;
//! - `mul_small`: one-limb value times a word equals the `u128` product;
//!   total on any three limbs times any word;
//! - `div_small`: total on any three limbs and any word, zero included, with
//!   the remainder below the divisor;
//! - `shl` (any shift of a `u64`, equal to the `u128` shift when it is below
//!   64) and `shr` (any shift of a `u128`, with the sticky bit); both total
//!   on any three limbs and any shift;
//! - `divrem_step`, the step of `divrem`'s long division, on any remainder,
//!   divisor, quotient limbs, bit and bit index: total, invariant kept, and a
//!   remainder below the divisor stays below it without loss when the
//!   divisor has a spare bit (the loop invariant that makes `divrem` exact);
//! - `pow10_word` and `pow5_word`, the last factor of `mul_pow10`, `mul_pow5`
//!   and `div_pow5`, equal to `10^k` and `5^k` (the rest of those loops is
//!   `mul_small` or `div_small` by a constant, with the counter falling by
//!   19 or 27); `to_decimal` is `div_small` and `push_u64` in loops.
//!
//! Kani found two real bugs here, both only when a value no longer fits:
//! `add_small` and `shl1_or` (the shift of `divrem_step`) with a carry out of
//! the top limb left a zero top limb (invariant broken). Fixed by trimming.
//!
//! # StringToNumber
//!
//! `string_to_number(&str)` is `string_to_number_bytes(s.as_bytes(), tables())`,
//! on bytes: the old `&str` version crashed the Kani compiler in `char`
//! decoding (`trim_matches` over `char`s and `char::to_digit`), so trimming is
//! now `trim_str_whitespace` on UTF-8 bytes and radix digits are
//! `digit_in_radix` (`tests/trim.rs` compares the trimmer with
//! `trim_matches(is_str_whitespace)` on every Unicode scalar value).
//!
//! - `string_to_number_bytes::<2>` with a table that has no Eisel-Lemire
//!   entry: total on every byte string of up to 3 bytes over a 12-byte
//!   alphabet. That covers whitespace trimming, signs, the radix prefix,
//!   `Infinity`'s first letter, `scan_decimal` and Clinger's fast path.
//! - `round_to_f64` (every `q`, `exp2`, `sticky`), `eisel_lemire` (every
//!   `w`, `q` and every table entry with its top bit set), `scan_decimal` on
//!   every byte string of up to 5 bytes, `leading_digits` on every 3 + 3 digit
//!   literal with any exponent, and `radix_value` on every 3-byte string in
//!   each radix.
//! - The exact path `decimal_exact_in` is a loop of `exact_digit_step`
//!   (total on any big integer and any counters), then `mul_pow10` and
//!   `round_big` (total on any three limbs), or `pow10`, `shl`, `divrem` and
//!   `round_quotient` (total on any quotient, remainder and scale).
//!
//! Not proven: `tables()` builds the powers-of-five tables once, by loops
//! over about 700 entries of `pow5`, `shl`, `shr`, `div_pow5` and
//! `add_small` at 32 limbs; those operations are proven at small `N`, the
//! entries are checked by the differential tests, and the loops are over
//! fixed ranges.
//!
//! # Number to string, `toFixed`, `toExponential`, `toPrecision`
//!
//! - Ryū (`shortest`): `mul_shift` (every 57-bit `m`, 125-bit `mul` and
//!   shift), `log10_pow2`, `log10_pow5`, `pow5bits`, `pow5_factor` (any
//!   word); steps 1 to 3 (`d2d_interval`) for every finite double's fields
//!   and any table entry below 2^125, in two harnesses by the sign of the
//!   binary exponent; and every step of step 4 (`trailing_step`,
//!   `vm_zero_step`, `general_first_step`, `general_step`, the two
//!   roundings) from any state, each continuing step making `vp` or `vm`
//!   smaller.
//! - `push_u64` is `decimal_digit` (any word: the digit and the rest are
//!   exact) at most 20 times and `push_padded` (any buffer, count and width
//!   up to 25).
//! - The layouts: `layout_decimal` (Number::toString steps 5 to 12),
//!   `fixed_point` (`toFixed` step 10), `exponential_layout` (`toExponential`
//!   steps 11 to 13) and `precision_layout` (`toPrecision` steps 10.c to 13),
//!   on every digit string of one to three digits, any sign, any `f` up to 4
//!   and any `i64` exponent. Each is cut before its exponent (`*_parts`):
//!   the exponent is then `e`, a sign and `push_u64` (above), because
//!   `push_u64`'s 20 symbolic divisions in the same formula ran past ten
//!   minutes.
//! - `scaled_round` and `exponent_digits` are joins: `shl`, `mul_pow10`,
//!   `add_assign`, `divrem` and `cmp_big` in straight-line code and an
//!   eight-step loop.
//!
//! # BigInt (`js_bigint`, the `Vec`-backed `bigint::Big`)
//!
//! Proven: `digit_value` and `digit_char` (total, below 36, mutually inverse,
//! exactly the ASCII alphanumerics), `chunk_power` (the largest power of each
//! radix 2 to 36 in a `u64`), `Big`'s `mul_small` and `div_small` total on any
//! two limbs, `cmp_big` is `u128` order and `bit_len`/`bit` match `u128`,
//! one-limb `mul_small` then `add_small` against `u128` arithmetic, and
//! `Big::add_small` against `u128` addition. The steps of the conversions:
//! `chunk_value` (any chunk of up to 4 bytes in any radix: the digits' value
//! and `radix^len`), `low_digit` (any word in any radix: a digit of the
//! radix, and the rest smaller) and `bits_digit` (any digit of any two-limb
//! magnitude in radix 2 to 32). `parse_magnitude` is a loop of
//! `chunk_value`, `mul_small` and `add_small`; `magnitude_digits` of
//! `bits_digit`, or of `div_small` and `push_chunk` (a loop of `low_digit`
//! over a 64-byte buffer). BigInt magnitudes are unbounded, so `Big` stays
//! `Vec`-backed; that the same code is total on more limbs is the argument
//! above, and `tests/bigint.rs` runs it against an independent reference.
//! `string_to_bigint` now trims bytes (`string_to_bigint_bytes`), as
//! StringToNumber does.

use crate::bigint::Big;
use crate::fixed::FixedBig;
use crate::js_bigint::{chunk_power, digit_char, digit_value};
use crate::parse::{
    Decimal, eisel_lemire, leading_digits, radix_value, round_to_f64, scan_decimal,
    string_to_number_bytes,
};
use crate::shortest::{log10_pow2, log10_pow5, mul_shift};
use crate::tables::{Tables, pow5bits};

#[kani::proof]
#[kani::unwind(4)]
fn big_add_small_is_u128_sum() {
    let x: u128 = kani::any();
    let a: u64 = kani::any();
    kani::assume(x <= u128::MAX - u128::from(a));
    let mut b = Big::from_u128(x);
    b.add_small(a);
    assert!(b.low_u128() == x + u128::from(a));
}

#[kani::proof]
fn round_to_f64_is_total() {
    let q: u64 = kani::any();
    let e: i64 = kani::any();
    let sticky: bool = kani::any();
    let v = round_to_f64(q, e, sticky);
    assert!(!v.is_nan());
    assert!(v.is_sign_positive());
}

#[kani::proof]
fn eisel_lemire_total() {
    let w: u64 = kani::any();
    let q: i64 = kani::any();
    let entry: u128 = kani::any();
    kani::assume(entry >> 127 == 1);
    if let Some(v) = eisel_lemire(w, q, entry) {
        assert!(!v.is_nan());
        assert!(v.is_sign_positive());
    }
}

#[kani::proof]
fn log10_pow2_is_bounded() {
    let e: i64 = kani::any();
    kani::assume((0..=1650).contains(&e));
    let r = log10_pow2(e);
    assert!(0 <= r && r <= e);
}

#[kani::proof]
fn log10_pow5_is_bounded() {
    let e: i64 = kani::any();
    kani::assume((0..=2620).contains(&e));
    let r = log10_pow5(e);
    assert!(0 <= r && r <= e);
}

#[kani::proof]
fn pow5bits_is_total() {
    let e: u32 = kani::any();
    let _ = pow5bits(e);
}

#[kani::proof]
fn mul_shift_is_total() {
    let m: u64 = kani::any();
    let mul: u128 = kani::any();
    let j: i64 = kani::any();
    kani::assume(m < 1 << 57 && mul < 1 << 125);
    let _ = mul_shift(m, mul, j);
}

#[kani::proof]
#[kani::unwind(8)]
fn scan_decimal_is_total() {
    let bytes: [u8; 5] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 5);
    if let Some(d) = scan_decimal(&bytes[..n]) {
        assert!(d.int.len() + d.frac.len() <= n);
        let (_w, _q, _t) = leading_digits(&d);
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn leading_digits_is_total() {
    let int: [u8; 3] = kani::any();
    let frac: [u8; 3] = kani::any();
    for b in int.iter().chain(frac.iter()) {
        kani::assume(b.is_ascii_digit());
    }
    let exp: i64 = kani::any();
    let d = Decimal {
        int: &int,
        frac: &frac,
        exp,
    };
    let (w, _q, _t) = leading_digits(&d);
    assert!(w < 1_000_000);
}

#[kani::proof]
#[kani::unwind(6)]
fn radix_value_is_total() {
    let bytes: [u8; 3] = kani::any();
    let bits: u32 = kani::any();
    kani::assume(bits == 1 || bits == 3 || bits == 4);
    if let Some(v) = radix_value(&bytes, bits) {
        assert!(!v.is_nan());
        assert!(v.is_sign_positive());
    }
}

// ---- BigInt parsing and printing (`js_bigint`): the small, bounded pieces ----

#[kani::proof]
fn digit_value_is_below_36_and_inverts_digit_char() {
    let b: u8 = kani::any();
    if let Some(d) = digit_value(b) {
        assert!(d < 36);
        // Re-printing gives the lowercase form of the same digit.
        let c = digit_char(d);
        assert!(c.is_some());
        assert!(c.map(|c| c.to_ascii_lowercase()) == Some(b.to_ascii_lowercase()));
        // Exactly the ASCII alphanumerics are digits.
        assert!(b.is_ascii_alphanumeric());
    } else {
        assert!(!b.is_ascii_alphanumeric());
    }
}

#[kani::proof]
fn digit_char_is_total_and_inverts_digit_value() {
    let d: u32 = kani::any();
    match digit_char(d) {
        Some(c) => {
            assert!(d < 36);
            assert!(digit_value(c) == Some(d));
            assert!(c.is_ascii_digit() || c.is_ascii_lowercase());
        }
        None => assert!(d >= 36),
    }
}

#[kani::proof]
#[kani::unwind(66)]
fn chunk_power_is_the_largest_power_in_a_word() {
    let radix: u32 = kani::any();
    kani::assume((2..=36).contains(&radix));
    let (p, k) = chunk_power(radix);
    assert!(k >= 1 && k <= 63);
    assert!(p >= u64::from(radix));
    // The largest: one more factor of the radix would not fit.
    assert!(p.checked_mul(u64::from(radix)).is_none());
}

#[kani::proof]
#[kani::unwind(6)]
fn single_limb_mul_add_is_u128_arithmetic() {
    // The step `parse_magnitude` takes: `mag = mag * m + a`, for a one-limb
    // magnitude (the product spills into a second limb).
    let x: u64 = kani::any();
    let m: u64 = kani::any();
    let a: u64 = kani::any();
    let mut b = Big::from_u64(x);
    b.mul_small(m);
    b.add_small(a);
    let want = u128::from(x) * u128::from(m);
    kani::assume(want <= u128::MAX - u128::from(a));
    assert!(b.low_u128() == want + u128::from(a));
}

// ---- `Big` on up to two limbs: the operations that finish ----

#[kani::proof]
#[kani::unwind(5)]
fn big_mul_small_two_limbs_is_total() {
    // Any two-limb value times any word: no panic, no overflow, no
    // out-of-bounds access. (The value is not checked: a 128-bit
    // multiplication against `u128` does not finish.)
    let x: u128 = kani::any();
    let m: u64 = kani::any();
    let mut b = Big::from_u128(x);
    b.mul_small(m);
}

#[kani::proof]
#[kani::unwind(5)]
fn big_div_small_two_limbs_is_total() {
    // Likewise for division by any word, zero included.
    let x: u128 = kani::any();
    let m: u64 = kani::any();
    let mut b = Big::from_u128(x);
    let _ = b.div_small(m);
}

#[kani::proof]
#[kani::unwind(5)]
fn big_cmp_is_u128_order() {
    let x: u128 = kani::any();
    let y: u128 = kani::any();
    assert!(Big::from_u128(x).cmp_big(&Big::from_u128(y)) == x.cmp(&y));
}

#[kani::proof]
#[kani::unwind(5)]
fn big_bit_len_and_bit_match_u128() {
    let x: u128 = kani::any();
    let i: u64 = kani::any();
    let b = Big::from_u128(x);
    assert!(b.bit_len() == u64::from(128 - x.leading_zeros()));
    let want = i < 128 && (x >> i) & 1 == 1;
    assert!(b.bit(i) == want);
}

// ---- `FixedBig<N>` (array-backed): the same generic code at small `N` ----

type B1 = FixedBig<1>;
type B2 = FixedBig<2>;
type B3 = FixedBig<3>;

#[kani::proof]
#[kani::unwind(5)]
fn fixed_from_u128_is_u128() {
    let x: u128 = kani::any();
    let i: u64 = kani::any();
    let b = B2::from_u128(x);
    assert!(b.invariant() && !b.lost());
    assert!(b.low_u128() == x);
    assert!(b.bit_len() == u64::from(128 - x.leading_zeros()));
    assert!(b.bit(i) == (i < 128 && (x >> i) & 1 == 1));
    assert!(b.is_zero() == (x == 0));
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_cmp_is_u128_order() {
    let x: u128 = kani::any();
    let y: u128 = kani::any();
    assert!(B2::from_u128(x).cmp_big(&B2::from_u128(y)) == x.cmp(&y));
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_add_small_is_u128_sum() {
    let x: u128 = kani::any();
    let a: u64 = kani::any();
    let mut b = B2::from_u128(x);
    b.add_small(a);
    assert!(b.invariant());
    assert!(b.low_u128() == x.wrapping_add(u128::from(a)));
    assert!(b.lost() == x.checked_add(u128::from(a)).is_none());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_mul_small_is_total() {
    // Three limbs of any value times any word: total, invariant kept.
    let x: [u64; 3] = kani::any();
    let m: u64 = kani::any();
    let mut b = B3::from_limbs(x);
    b.mul_small(m);
    assert!(b.invariant());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_mul_small_one_limb_is_u128_product() {
    let x: u64 = kani::any();
    let m: u64 = kani::any();
    let mut b = B2::from_u64(x);
    b.mul_small(m);
    assert!(b.invariant() && !b.lost());
    assert!(b.low_u128() == u128::from(x) * u128::from(m));
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_div_small_is_total() {
    let x: [u64; 3] = kani::any();
    let d: u64 = kani::any();
    let mut b = B3::from_limbs(x);
    let r = b.div_small(d);
    assert!(b.invariant());
    assert!(d == 0 || r < d);
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_shl_is_total_and_u128_shift() {
    let x: u64 = kani::any();
    let bits: u64 = kani::any();
    let b = B2::from_u64(x);
    let s = b.shl(bits);
    assert!(s.invariant());
    if bits < 64 {
        assert!(s.low_u128() == u128::from(x) << bits);
        assert!(!s.lost());
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_shl_three_limbs_is_total() {
    let x: [u64; 3] = kani::any();
    let bits: u64 = kani::any();
    let s = B3::from_limbs(x).shl(bits);
    assert!(s.invariant());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_shr_is_u128_shift() {
    let x: u128 = kani::any();
    let bits: u64 = kani::any();
    let (s, sticky) = B2::from_u128(x).shr(bits);
    assert!(s.invariant() && !s.lost());
    if bits < 128 {
        assert!(s.low_u128() == x >> bits);
        assert!(sticky == (x & ((1u128 << bits) - 1) != 0));
    } else {
        assert!(s.is_zero() && sticky == (x != 0));
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_shr_three_limbs_is_total() {
    let x: [u64; 3] = kani::any();
    let bits: u64 = kani::any();
    let (s, _) = B3::from_limbs(x).shr(bits);
    assert!(s.invariant());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_add_assign_is_u128_sum() {
    let x: u128 = kani::any();
    let y: u128 = kani::any();
    let mut b = B2::from_u128(x);
    b.add_assign(&B2::from_u128(y));
    assert!(b.invariant());
    assert!(b.low_u128() == x.wrapping_add(y));
    assert!(b.lost() == x.checked_add(y).is_none());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_add_assign_three_limbs_is_total() {
    let x: [u64; 3] = kani::any();
    let y: [u64; 3] = kani::any();
    let mut b = B3::from_limbs(x);
    b.add_assign(&B3::from_limbs(y));
    assert!(b.invariant());
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_sub_assign_is_u128_difference() {
    let x: u128 = kani::any();
    let y: u128 = kani::any();
    let mut b = B2::from_u128(x);
    b.sub_assign(&B2::from_u128(y));
    assert!(b.invariant() && !b.lost());
    assert!(b.low_u128() == x.saturating_sub(y));
}

#[kani::proof]
#[kani::unwind(5)]
fn fixed_sub_assign_three_limbs_is_total() {
    let x: [u64; 3] = kani::any();
    let y: [u64; 3] = kani::any();
    let mut b = B3::from_limbs(x);
    b.sub_assign(&B3::from_limbs(y));
    assert!(b.invariant());
}

// ---- StringToNumber on bytes ----

/// Tables with no Eisel-Lemire entry: every decimal that Clinger's fast path
/// does not take goes to the exact path.
fn no_tables() -> Tables {
    Tables {
        el: Vec::new(),
        pow5_split: Vec::new(),
        pow5_inv_split: Vec::new(),
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn string_to_number_bytes_three_bytes_is_total() {
    // Every byte string of up to 3 bytes over an alphabet that has a digit,
    // each sign, the point, both exponent letters, the radix letter, a space,
    // two bytes of a multi-byte whitespace character, and `I`.
    let bytes: [u8; 3] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 3);
    for b in &bytes {
        kani::assume(matches!(
            *b,
            b'0' | b'1' | b'9' | b'.' | b'e' | b'-' | b'+' | b' ' | b'x' | b'I' | 0xE2 | 0x80
        ));
    }
    let _ = string_to_number_bytes::<2>(&bytes[..n], &no_tables());
}

// ---- The loop steps of the exact paths: each on every state ----
//
// Every loop of `FixedBig`, of the exact parse and of Ryū's step 4 is a
// step function called until it says stop. These harnesses run each step
// once from *every* state (not only the states a bounded run reaches), so
// any number of steps is total; where the loop's termination rests on the
// step, the harness also checks the step's measure falls.

#[kani::proof]
#[kani::unwind(21)]
fn pow10_word_is_exact() {
    let k: u32 = kani::any();
    let p = crate::fixed::pow10_word(k);
    if k <= 19 {
        assert!(Some(p) == 10u64.checked_pow(k));
    } else {
        assert!(p == u64::MAX);
    }
}

#[kani::proof]
#[kani::unwind(29)]
fn pow5_word_is_exact() {
    let k: u32 = kani::any();
    let p = crate::fixed::pow5_word(k);
    if k <= 27 {
        assert!(Some(p) == 5u64.checked_pow(k));
    } else {
        assert!(p == u64::MAX);
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn divrem_step_is_total() {
    // Any running remainder, divisor, quotient limbs, bit and index.
    let mut rem = B2::from_limbs(kani::any());
    let den = B2::from_limbs(kani::any());
    let mut quo: [u64; 2] = kani::any();
    let bit: bool = kani::any();
    let i: u64 = kani::any();
    let below = rem.cmp_big(&den) == std::cmp::Ordering::Less;
    B2::divrem_step(&mut rem, &mut quo, bit, &den, i);
    assert!(rem.invariant());
    // The loop invariant of the long division: a remainder below the
    // divisor stays below it, and fits, when the divisor has a spare bit.
    if below && den.bit_len() < 128 {
        assert!(rem.cmp_big(&den) == std::cmp::Ordering::Less);
        assert!(!rem.lost());
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn exact_digit_step_is_total() {
    let mut acc = crate::parse::ExactDigits::<2> {
        big: B2::from_limbs(kani::any()),
        taken: kani::any(),
        dropped: kani::any(),
        sticky: kani::any(),
    };
    let c: u8 = kani::any();
    kani::assume(c.is_ascii_digit());
    let before = acc.taken;
    crate::parse::exact_digit_step(&mut acc, c);
    assert!(acc.big.invariant());
    assert!(acc.taken == before || acc.taken == before.saturating_add(1));
}

#[kani::proof]
#[kani::unwind(5)]
fn round_big_is_total() {
    let big = B3::from_limbs(kani::any());
    let v = crate::parse::round_big(&big);
    assert!(!v.is_nan() && v.is_sign_positive());
}

#[kani::proof]
#[kani::unwind(5)]
fn round_quotient_is_total() {
    let quo = B2::from_limbs(kani::any());
    let rem = B2::from_limbs(kani::any());
    let s: i64 = kani::any();
    let v = crate::parse::round_quotient(&quo, &rem, s);
    assert!(!v.is_nan() && v.is_sign_positive());
}

// ---- Ryū (`shortest`): steps 1 to 3, and each step of step 4 ----

#[kani::proof]
#[kani::unwind(30)]
fn pow5_factor_is_total() {
    let v: u64 = kani::any();
    let c = crate::shortest::pow5_factor(v);
    // 5^28 > 2^64, so a word has at most 27 factors of five.
    assert!((0..=27).contains(&c));
}

/// Steps 1 to 3 for a double with a nonnegative binary exponent (the
/// biased exponent field at least 1077), any table entry below 2^125.
#[kani::proof]
#[kani::unwind(30)]
fn d2d_interval_positive_exponent_is_total() {
    let mantissa: u64 = kani::any();
    let exponent: u32 = kani::any();
    kani::assume(mantissa < 1 << 52 && (1077..2047).contains(&exponent));
    let entry: u128 = kani::any();
    kani::assume(entry < 1 << 125);
    let iv = crate::shortest::d2d_interval(mantissa, exponent, |_| entry, |_| entry);
    assert!(iv.e10 >= 0);
}

/// Steps 1 to 3 for a double with a negative binary exponent (subnormals
/// included), any table entry below 2^125.
#[kani::proof]
#[kani::unwind(30)]
fn d2d_interval_negative_exponent_is_total() {
    let mantissa: u64 = kani::any();
    let exponent: u32 = kani::any();
    kani::assume(mantissa < 1 << 52 && exponent < 1077);
    let entry: u128 = kani::any();
    kani::assume(entry < 1 << 125);
    let iv = crate::shortest::d2d_interval(mantissa, exponent, |_| entry, |_| entry);
    assert!(iv.e10 <= 0);
}

fn any_shorten() -> crate::shortest::Shorten {
    crate::shortest::Shorten {
        vr: kani::any(),
        vp: kani::any(),
        vm: kani::any(),
        removed: kani::any(),
        last_removed: kani::any(),
        vm_trailing: kani::any(),
        vr_trailing: kani::any(),
        round_up: kani::any(),
    }
}

/// Every step of Ryū's step 4, once from any state: total, and a step that
/// continues makes `vp` (or `vm`) strictly smaller, so each loop ends.
#[kani::proof]
fn shorten_steps_are_total_and_decrease() {
    use crate::shortest::{
        general_first_step, general_round, general_step, trailing_round, trailing_step,
        vm_zero_step,
    };
    let st = any_shorten();
    let mut a = st;
    if trailing_step(&mut a) {
        assert!(a.vp < st.vp);
    } else {
        assert!(a == st);
    }
    let mut b = st;
    if vm_zero_step(&mut b) {
        assert!(b.vm < st.vm);
    } else {
        assert!(b == st);
    }
    let mut c = st;
    general_first_step(&mut c);
    assert!(c.vp <= st.vp);
    let mut d = st;
    if general_step(&mut d) {
        assert!(d.vp < st.vp);
    } else {
        assert!(d == st);
    }
    let _ = trailing_round(&st, kani::any());
    let _ = general_round(&st);
}

// ---- Laying out digits (`format`), on short digit strings ----

/// Up to three ASCII digits (at least one), as a `&str` over `buf`.
fn digits_3(buf: &[u8; 3]) -> &str {
    let n: usize = kani::any();
    kani::assume((1..=3).contains(&n));
    for b in buf {
        kani::assume(b.is_ascii_digit());
    }
    std::str::from_utf8(buf.get(..n).unwrap_or(b"0")).unwrap_or("0")
}

#[kani::proof]
fn decimal_digit_is_exact() {
    let n: u64 = kani::any();
    let (c, rest) = crate::bigint::decimal_digit(n);
    assert!(c.is_ascii_digit());
    assert!(u64::from(c - b'0') + rest * 10 == n);
}

/// `push_u64`'s output step: any buffer, any count of digits used, and any
/// width up to 25 (callers pass 0 and 19).
#[kani::proof]
#[kani::unwind(27)]
fn push_padded_is_total() {
    let buf: [u8; 20] = kani::any();
    for b in &buf {
        kani::assume(b.is_ascii_digit());
    }
    let used: usize = kani::any();
    kani::assume((1..=20).contains(&used));
    let width: usize = kani::any();
    kani::assume(width <= 25);
    let mut s = String::with_capacity(32);
    crate::bigint::push_padded(&mut s, &buf, used, width);
    assert!(s.len() == used.max(width));
}

#[kani::proof]
#[kani::unwind(8)]
fn layout_decimal_is_total() {
    let buf: [u8; 3] = kani::any();
    let digits = digits_3(&buf);
    let n: i64 = kani::any();
    let neg: bool = kani::any();
    let (s, e) = crate::format::layout_decimal_parts(neg, digits, n);
    assert!(!s.is_empty());
    let _ = e;
}

#[kani::proof]
#[kani::unwind(8)]
fn fixed_point_is_total() {
    let buf: [u8; 3] = kani::any();
    let m = digits_3(&buf);
    let f: usize = kani::any();
    kani::assume(f <= 4);
    let s = crate::format::fixed_point(m, f);
    assert!(!s.is_empty());
}

#[kani::proof]
#[kani::unwind(8)]
fn exponential_layout_is_total() {
    let buf: [u8; 3] = kani::any();
    let m = digits_3(&buf);
    let e: i64 = kani::any();
    let (s, x) = crate::format::exponential_layout_parts(kani::any(), m, e, kani::any());
    assert!(!s.is_empty() && x == Some(e));
}

#[kani::proof]
#[kani::unwind(8)]
fn precision_layout_is_total() {
    let buf: [u8; 3] = kani::any();
    let m = digits_3(&buf);
    let p: i64 = kani::any();
    kani::assume((1..=100).contains(&p));
    let e: i64 = kani::any();
    let (s, _) = crate::format::precision_layout_parts(kani::any(), m, e, p);
    assert!(!s.is_empty());
}

// ---- BigInt: the per-digit and per-chunk steps ----

#[kani::proof]
fn low_digit_is_total() {
    let n: u64 = kani::any();
    let r: u64 = kani::any();
    kani::assume((2..=36).contains(&r));
    let (c, rest) = crate::js_bigint::low_digit(n, r);
    // A digit character of the radix, and the rest smaller (so
    // `push_chunk`'s loop, which stops at zero, makes progress). That the
    // digit is `n % r` is not asserted: a second symbolic 64-bit division
    // took CBMC over five minutes.
    assert!(digit_value(c).is_some_and(|d| u64::from(d) < r));
    assert!(n == 0 || rest < n);
}

#[kani::proof]
#[kani::unwind(7)]
fn bits_digit_is_total() {
    let x: u128 = kani::any();
    let i: u64 = kani::any();
    let bits: u64 = kani::any();
    kani::assume((1..=5).contains(&bits));
    let c = crate::js_bigint::bits_digit(&Big::from_u128(x), i, bits);
    assert!(digit_value(c).is_some_and(|d| d < 1 << bits));
}

#[kani::proof]
#[kani::unwind(6)]
fn chunk_value_is_total() {
    let buf: [u8; 4] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 4);
    let radix: u32 = kani::any();
    kani::assume((2..=36).contains(&radix));
    if let Some((acc, mult)) = crate::js_bigint::chunk_value(&buf[..n], radix) {
        // Four digits of radix at most 36 are below 36^4.
        assert!(acc < mult && mult <= 36 * 36 * 36 * 36);
    }
}
