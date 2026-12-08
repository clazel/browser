# clazel-js-number

Part of [Clazel](../../README.md). ECMAScript's Number conversions
([phase-7.md](../../docs/phases/phase-7.md) item 7.11): no dependencies, no
`unsafe`.

| Function | What it is |
| --- | --- |
| `string_to_number(&str) -> f64` | StringToNumber (§7.1.4.1.1†): white space, decimal, `Infinity`, `0x`/`0o`/`0b`. Correctly rounded: Clinger's exact path, Eisel–Lemire, and an exact big-integer fallback. |
| `number_to_string(f64) -> String` | Number::toString, radix 10 (§6.1.6.1.20†): the shortest digits that round-trip, by Ryū. |
| `to_fixed`, `to_exponential`, `to_precision` | The three `Number.prototype` formatters (§21.1.3†), exact, by big integers. |
| `string_to_bigint(&str) -> Option<BigInt>` | StringToBigInt (§7.1.14†): white space, sign, decimal, `0x`/`0o`/`0b`, empty string is `0n`; `None` is the spec's `undefined`. |
| `bigint_literal_value(&str) -> Option<BigInt>` | The value of a lexer BigInt literal (`n` suffix, `_` separators, §12.9.3†). |
| `BigInt::to_string_radix(u32)` | BigInt::toString (§6.1.6.2.23†), radix 2 to 36, lowercase; `RangeError` outside that. |

`BigInt` is a sign and a `Big` magnitude (zero is never negative, unbounded,
`Vec`-backed). The Number conversions use the fixed-capacity `FixedBig<N>`
instead (64 limbs for StringToNumber's exact path, 32 for the formatters and
the tables), which Kani can reason about. Conversion takes a word-sized chunk of digits at a
time (quadratic), with a bit-extraction path for radix 2, 4, 8, 16 and 32.

† The section numbers are from `phase-7.md`; the spec text is not vendored, so
they are unchecked against the pinned commit (`clazel-js-lexer/SPEC-PIN.md`).

## Status: tier 1, target tier 1

Tier 1 (phase-7.md 7.0(a)): the claim stands only once CI's full verification
of the pull request that raised it is green. What it covers, exactly:

- **Kani harnesses** (`src/proofs.rs`, the list and the bounds are in its
  header): every **step** of the conversions is proven free of panics and
  overflow on every state of its type, not only on short inputs. The exact
  big-integer paths, Ryū and the BigInt conversions were cut into steps for
  this (`divrem_step`, `exact_digit_step`, `round_big`, `round_quotient`,
  `d2d_interval`, the four steps of Ryū's digit removal, `decimal_digit`,
  `push_padded`, `low_digit`, `bits_digit`, `chunk_value`, the layouts up to
  the exponent), and every loop is a loop of one such step: over an
  iterator, over a counter that falls by a constant, or until a measure the
  harness checks falls (Ryū's).
- **The joins** between the steps are not run by Kani. They are
  straight-line code with checked or saturating arithmetic and `get` for
  every access, which the workspace lints enforce. `FixedBig` is proven at
  one to three limbs and runs at 32 and 64; the code is generic in the limb
  count and touches limbs only through `get`, `take` and `zip`, so that is an
  argument, not a Kani result.
- **Not covered by a harness**: `tables()` (built once, by loops over fixed
  ranges of proven `FixedBig` operations at 32 limbs).

The evidence for the joins and for correctness is the tests:

- **Differential tests** (`tests/differential.rs`) against Rust's correctly
  rounded `f64` parsing and shortest `Display`/`LowerExp`: every `f32` widened
  (a stride in a debug `cargo test`, every pattern with
  `CLAZEL_F32_STRIDE=1` in a release build, a far larger stride under Miri),
  300,000 random doubles and 400,000 random decimal strings from a fixed-seed
  generator, exact halfway cases between neighbouring doubles, and
  `toFixed`/`toExponential`/`toPrecision` against `{:.*}` and `{:.*e}`.
- **BigInt tests** (`tests/bigint.rs`) against an independent `Vec<u32>`
  schoolbook reference (parse by multiply-add, print by repeated division by
  the radix): random values in every radix 2 to 36, all radix pairs, every
  limb boundary up to 2^300, and the syntax edges of StringToBigInt and
  literals.

Kani found two real bugs while the steps were cut, both only when a
`FixedBig` value no longer fits its limbs (a carry out of the top limb left a
zero top limb): in `add_small`, and in the shift of `divrem`'s step.

## Not here yet

- Heap storage for BigInts (item 7.5): this crate parses and prints them.
- Number::toString for a radix other than 10.
- The powers-of-five tables are computed on first use from `FixedBig`, not stored.
  A later change can emit them as a checked-in constant, as `cargo xtask
  tables` does for IDNA.

## A difference from Rust's `Display`

Where the exact value of a double is halfway between two equally short
decimals, ECMA-262 picks the one with the even last digit; Rust's formatter
rounds the tie up (for example `-181082718617782.625`: JavaScript prints
`...62`, Rust prints `...63`). The tests assert that every disagreement with
Rust is such a tie, with the even digit on our side.
