# clazel-json

JSON text to values, and `JSON.stringify`'s string quoting, specified for
formal verification with Verus. Part of [Clazel](../../README.md), a web
browser built from the bottom up by AI using formal verification instead of
trust.

## What it is

- the ECMA-404 grammar, and the value ECMA-262's `JSON.parse` constructs from
  a text that matches it (reviving is out of scope), as a tree this crate
  owns, not the JavaScript heap's objects;
- QuoteJSONString (ECMA-262 §25.5.2.3†).

Strings are `u32` code points on the way in and `u16` code units in values,
as a JavaScript string is. Numbers keep their source text: their Number value
belongs to `clazel-js-number`. Arrays and objects may nest `max_depth()`
(512) levels; a deeper text is an error, a listed deviation from the
standard, which sets no bound.

## Status

**Tier 2 (claimed; it stands once CI's full verification is green on the
pull request that raised it).** The spec, the contracts, the examples and
the certified mutations were committed first; then the executable parser
(`parse::parse`) and quoter (`quote::quote`), each proven by Verus to equal
the spec on every input (no precondition), and so free of panics and
overflow. A second transcription, `src/independent.rs`, was written from
RFC 8259's ABNF and is proven equal to the spec in `src/equivalence.rs`
(`theorem_json_text_equivalent`: `json_parse(text)` is `json_text(text)`
read through `to_prim`, for every text; the only change `to_prim` makes is
code points to UTF-16 code units in strings). The quoter has no second
transcription. All 15 mutations in `mutations.json` are certified kills.

Conformance:

- `tests/conformance_test262.rs`: Test262's `built-ins/JSON/parse` (vendored
  in `clazel-js-lexer`'s Test262 copy, same commit). The lexer reads each
  test, and every `JSON.parse` call on a literal text is one unit: 100
  units (35 to reject inside `assert.throws(SyntaxError, ...)`, 47 to
  accept, 18 to accept with an asserted value), all pass. 25 of the 77
  files have no such call (revivers, property attributes, texts built at
  run time) and give no unit.
- `tests/conformance_jsontestsuite.rs`: JSONTestSuite's `test_parsing/`
  (`tests/data/jsontestsuite/`), each file UTF-8 decoded as the web does: 95
  of 95 `y_` accepted, 188 of 188 `n_` rejected, and the 35 `i_` files each
  answered as listed in the test, with the reason.
- `tests/conformance_differential.rs`: against `serde_json` (a
  dev-dependency): every text of up to four characters over a 21-character
  alphabet (204,205 texts) and 20,000 random and damaged texts agree on
  acceptance and on the value, but for two listed kinds of text `serde_json`
  cannot represent (a lone surrogate, a number beyond the `f64` range).

`tests/behaviour.rs` is a hand-written check of the spec's reading.

Nothing here is verified against the standard's text yet: the spec was
written without access to ECMA-404 or ECMA-262, and its header says so (the
† mark is the convention in `docs/phases/phase-7.md`).

## Layout

`src/spec.rs` (the transcription), `src/tree.rs` (the executable tree and
its meaning), `src/contract.rs`, `src/parse.rs` and `src/quote.rs` (the
executable code and its proofs), `src/independent.rs` (RFC 8259) and
`src/equivalence.rs` (its proof against the spec), `src/examples.rs`, `src/lemmas.rs` and
`mutations.json`, as in `clazel-base64`.
