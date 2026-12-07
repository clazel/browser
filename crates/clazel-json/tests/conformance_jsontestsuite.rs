//! JSONTestSuite's parsing tests (`tests/data/jsontestsuite/`, its inventory
//! `tests/generated/jsontestsuite.rs`) through the parser.
//!
//! Each file is one unit. Its bytes become code points the way the web
//! turns a JSON response into text before `JSON.parse` sees it: Encoding
//! §UTF-8 decode† (a leading UTF-8 byte order mark removed, and each
//! ill-formed sequence replaced by U+FFFD, as `Body.json()` does, Fetch
//! §"parse JSON from bytes"†). Rust's `String::from_utf8_lossy` replaces
//! exactly the maximal subparts the Encoding Standard does. The decoding is
//! the caller's: `clazel_json::parse::parse` takes code points.
//!
//! - **"JSONTestSuite y_ (must accept)"** and **"JSONTestSuite n_ (must
//!   reject)"**: the parser accepts each `y_` file and rejects each `n_` file,
//!   except those in [`EXPECTED_FAILURES`], each listed with its reason. A
//!   listed file that passes fails the run, so the list cannot go stale.
//! - **"JSONTestSuite i_ (implementation-defined)"**: each `i_` file has the
//!   answer [`IMPLEMENTATION_DEFINED`] lists for it, with why; a file with a
//!   different answer, or not listed, fails the run.

use clazel_json::parse::parse;
use std::path::PathBuf;

include!("generated/jsontestsuite.rs");

/// `y_` files we reject and `n_` files we accept, and why. There are none:
/// every `y_` file is accepted and every `n_` file rejected.
const EXPECTED_FAILURES: &[(&str, &str)] = &[];

/// A number of any size is grammatical (ECMA-404 sets no limit);
/// `JSON.parse` reads it as the nearest Number, `Infinity` or 0 included.
const NUMBER: &str = "accepted: ECMA-404 sets no limit on a number's size or exponent; its value (the nearest Number, possibly Infinity or 0) is clazel-js-number's";
/// A `\u` escape of a lone or misordered surrogate is grammatical.
const SURROGATE: &str = "accepted: a \\u escape of any code unit is grammatical, and JSON.parse keeps a lone surrogate as a code unit of the string (ECMA-262 §25.5.1†)";
/// Bytes that are not UTF-8 inside a string.
const ILL_FORMED: &str = "accepted: UTF-8 decode replaces the ill-formed bytes inside the string with U+FFFD, and the string is then valid";
/// UTF-16 bytes read as UTF-8.
const UTF16: &str = "rejected: the bytes are UTF-16, and their UTF-8 decoding has U+0000 between the characters, outside any string";

/// Whether the parser accepts each `i_` file, and why.
const IMPLEMENTATION_DEFINED: &[(&str, bool, &str)] = &[
    ("i_number_double_huge_neg_exp.json", true, NUMBER),
    ("i_number_huge_exp.json", true, NUMBER),
    ("i_number_neg_int_huge_exp.json", true, NUMBER),
    ("i_number_pos_double_huge_exp.json", true, NUMBER),
    ("i_number_real_neg_overflow.json", true, NUMBER),
    ("i_number_real_pos_overflow.json", true, NUMBER),
    ("i_number_real_underflow.json", true, NUMBER),
    ("i_number_too_big_neg_int.json", true, NUMBER),
    ("i_number_too_big_pos_int.json", true, NUMBER),
    ("i_number_very_big_negative_int.json", true, NUMBER),
    ("i_object_key_lone_2nd_surrogate.json", true, SURROGATE),
    (
        "i_string_1st_surrogate_but_2nd_missing.json",
        true,
        SURROGATE,
    ),
    (
        "i_string_1st_valid_surrogate_2nd_invalid.json",
        true,
        SURROGATE,
    ),
    ("i_string_UTF-16LE_with_BOM.json", false, UTF16),
    ("i_string_UTF-8_invalid_sequence.json", true, ILL_FORMED),
    ("i_string_UTF8_surrogate_U+D800.json", true, ILL_FORMED),
    (
        "i_string_incomplete_surrogate_and_escape_valid.json",
        true,
        SURROGATE,
    ),
    ("i_string_incomplete_surrogate_pair.json", true, SURROGATE),
    (
        "i_string_incomplete_surrogates_escape_valid.json",
        true,
        SURROGATE,
    ),
    ("i_string_invalid_lonely_surrogate.json", true, SURROGATE),
    ("i_string_invalid_surrogate.json", true, SURROGATE),
    ("i_string_invalid_utf-8.json", true, ILL_FORMED),
    ("i_string_inverted_surrogates_U+1D11E.json", true, SURROGATE),
    ("i_string_iso_latin_1.json", true, ILL_FORMED),
    ("i_string_lone_second_surrogate.json", true, SURROGATE),
    (
        "i_string_lone_utf8_continuation_byte.json",
        true,
        ILL_FORMED,
    ),
    ("i_string_not_in_unicode_range.json", true, ILL_FORMED),
    ("i_string_overlong_sequence_2_bytes.json", true, ILL_FORMED),
    ("i_string_overlong_sequence_6_bytes.json", true, ILL_FORMED),
    (
        "i_string_overlong_sequence_6_bytes_null.json",
        true,
        ILL_FORMED,
    ),
    ("i_string_truncated-utf-8.json", true, ILL_FORMED),
    ("i_string_utf16BE_no_BOM.json", false, UTF16),
    ("i_string_utf16LE_no_BOM.json", false, UTF16),
    (
        "i_structure_500_nested_arrays.json",
        true,
        "500 levels, within the bound of 512 (`max_depth()`, phase-7.md 7.11; deeper is a SyntaxError, a listed deviation)",
    ),
    (
        "i_structure_UTF-8_BOM_empty_object.json",
        true,
        "UTF-8 decode removes the byte order mark, as the web's JSON response path does; what remains is `{}`",
    ),
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/jsontestsuite")
}

/// Encoding's UTF-8 decode: the BOM removed, ill-formed sequences replaced.
fn decode(bytes: &[u8]) -> Vec<u32> {
    let body = bytes.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(bytes);
    String::from_utf8_lossy(body)
        .chars()
        .map(u32::from)
        .collect()
}

/// One suite's tally.
#[derive(Default)]
struct Tally {
    pass: u64,
    xfail: u64,
    total: u64,
    fail: Vec<String>,
}

impl Tally {
    fn report(&self, name: &str) {
        println!(
            "clazel-conformance: suite=\"{name}\" pass={} xfail={} fail={} total={}",
            self.pass,
            self.xfail,
            self.fail.len(),
            self.total
        );
    }
}

#[test]
#[cfg_attr(miri, ignore = "reads files")]
fn jsontestsuite() -> Result<(), String> {
    let tests: Vec<&File> = FILES
        .iter()
        .filter(|f| f.path.starts_with("test_parsing/"))
        .collect();
    let (mut y, mut n, mut i) = (Tally::default(), Tally::default(), Tally::default());
    for (k, (name, _)) in EXPECTED_FAILURES.iter().enumerate() {
        assert!(
            tests
                .iter()
                .any(|f| f.path.strip_prefix("test_parsing/") == Some(name)),
            "{name} is not a vendored test"
        );
        assert!(
            EXPECTED_FAILURES.iter().take(k).all(|(m, _)| m != name),
            "{name} is listed twice"
        );
    }
    for f in &tests {
        let name = f.path.strip_prefix("test_parsing/").unwrap_or(f.path);
        let bytes = std::fs::read(root().join(f.path)).map_err(|e| format!("{}: {e}", f.path))?;
        let accepted = parse(&decode(&bytes)).is_some();
        let listed = EXPECTED_FAILURES.iter().find(|(m, _)| *m == name);
        let (t, want) = match name.get(..2) {
            Some("y_") => (&mut y, Some(true)),
            Some("n_") => (&mut n, Some(false)),
            Some("i_") => (&mut i, None),
            _ => return Err(format!("{name}: not a y_, n_ or i_ file")),
        };
        t.total = t.total.saturating_add(1);
        match want {
            Some(want) => match (accepted == want, listed) {
                (true, None) => t.pass = t.pass.saturating_add(1),
                (false, Some((_, reason))) => {
                    assert!(!reason.is_empty());
                    t.xfail = t.xfail.saturating_add(1);
                }
                (true, Some(_)) => t
                    .fail
                    .push(format!("{name}: listed as an expected failure, but passes")),
                (false, None) => t.fail.push(format!(
                    "{name}: {}",
                    if accepted { "accepted" } else { "rejected" }
                )),
            },
            None => match IMPLEMENTATION_DEFINED.iter().find(|(m, _, _)| *m == name) {
                Some((_, answer, reason)) if *answer == accepted => {
                    assert!(!reason.is_empty());
                    t.pass = t.pass.saturating_add(1);
                }
                Some((_, answer, _)) => t.fail.push(format!(
                    "{name}: listed as {}, but {}",
                    if *answer { "accepted" } else { "rejected" },
                    if accepted { "accepted" } else { "rejected" }
                )),
                None => t.fail.push(format!(
                    "{name}: not listed in IMPLEMENTATION_DEFINED ({})",
                    if accepted { "accepted" } else { "rejected" }
                )),
            },
        }
    }
    y.report("JSONTestSuite y_ (must accept)");
    n.report("JSONTestSuite n_ (must reject)");
    i.report("JSONTestSuite i_ (implementation-defined)");
    let fails: Vec<&String> = y.fail.iter().chain(&n.fail).chain(&i.fail).collect();
    assert!(
        fails.is_empty(),
        "{} unexpected results:\n{}",
        fails.len(),
        fails
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
    Ok(())
}
