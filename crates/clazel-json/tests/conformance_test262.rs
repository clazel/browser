//! Test262's `built-ins/JSON/parse` through the parser. The tests are
//! vendored in `clazel-js-lexer`'s copy of Test262, at the same commit as
//! the rest of it (`crates/clazel-js-lexer/tests/data/test262/SOURCE.md`),
//! and listed in its table (`tests/generated/test262.rs` there).
//!
//! A Test262 test is a JavaScript program, and this crate has no engine. So
//! the test reads each program with `clazel-js-lexer` (a dev-dependency) and
//! takes every call `JSON.parse(S)` or `JSON.parse(S, ...)` whose text `S` is
//! one string literal; its string value is the JSON text. Each such call is
//! one unit, judged by where it stands:
//!
//! - inside the arguments of `assert.throws(SyntaxError, ...)`, the text
//!   must be rejected;
//! - anywhere else it must be accepted, and when the call is the first
//!   argument of `assert.sameValue(JSON.parse(S), V` with `V` a string,
//!   numeric, `true`, `false` or `null` literal (a numeric one possibly
//!   after `-`), the value must be `V`: a string's code units, a number's
//!   value as an `f64` (both read by Rust's correctly rounded parser).
//!
//! The suite **"Test262 built-ins/JSON/parse literal texts"** counts those
//! calls. Every file of the directory is read; those with no such call (the
//! tests of the reviver, of `JSON.parse`'s property attributes, of texts built
//! by concatenation or of non-string arguments) give no unit, and their
//! number is printed. Expected failures are listed in [`EXPECTED_FAILURES`]
//! by file and text, with the reason; a listed one that passes fails the
//! run.

use clazel_js_lexer::api::{Next, Value};
use clazel_js_lexer::exec::next_token;
use clazel_js_lexer::spec::{ElementKind, Goal, TemplateKind};
use clazel_json::parse::parse;
use clazel_json::tree::Json;
use std::path::{Path, PathBuf};

/// A test's row in the generated table (`clazel-js-lexer`'s).
struct Case {
    path: &'static str,
    flags: &'static [&'static str],
    features: &'static [&'static str],
    includes: &'static [&'static str],
    negative: Option<(&'static str, &'static str)>,
    expect: Expect,
}

/// Whether a test is expected to pass, and if not why.
enum Expect {
    Run,
    Fail(&'static str),
}

include!("../../clazel-js-lexer/tests/generated/test262.rs");

/// `(file, JSON text, reason)`: units that fail for a listed reason.
const EXPECTED_FAILURES: &[(&str, &str, &str)] = &[];

const DIR: &str = "built-ins/JSON/parse/";

fn test_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../clazel-js-lexer/tests/data/test262/test")
}

/// One token: its kind, its text, and its string value if a string literal.
struct Tok {
    kind: ElementKind,
    text: String,
    units: Option<Vec<u16>>,
}

/// The names after which a `/` starts a regular expression.
const BEFORE_EXPRESSION: &[&str] = &[
    "return",
    "typeof",
    "instanceof",
    "in",
    "of",
    "new",
    "delete",
    "void",
    "throw",
    "case",
    "do",
    "else",
    "yield",
    "await",
    "extends",
];

/// Whether a `/` after `t` starts a regular expression, as a guess (as in
/// `clazel-js-lexer`'s `tests/conformance_test262.rs`).
fn regexp_after(t: &Tok) -> bool {
    match t.kind {
        ElementKind::Punctuator => !matches!(t.text.as_str(), ")" | "]"),
        ElementKind::RightBracePunctuator
        | ElementKind::DivPunctuator
        | ElementKind::Template(TemplateKind::Head | TemplateKind::Middle) => true,
        ElementKind::IdentifierName => BEFORE_EXPRESSION.contains(&t.text.as_str()),
        _ => false,
    }
}

/// The tokens of `src`, the goal symbol guessed from the token before.
fn tokens(src: &[u32]) -> Result<Vec<Tok>, String> {
    let mut out: Vec<Tok> = Vec::new();
    let mut pos = 0;
    let mut braces: Vec<bool> = Vec::new();
    loop {
        let in_template = braces.last() == Some(&true);
        let regexp = out.last().is_none_or(regexp_after);
        let goal = match (regexp, in_template) {
            (true, true) => Goal::InputElementRegExpOrTemplateTail,
            (false, true) => Goal::InputElementTemplateTail,
            (true, false) => Goal::InputElementRegExp,
            (false, false) => Goal::InputElementDiv,
        };
        match next_token(src, pos, goal, true) {
            Ok(Next::Eof { .. }) => return Ok(out),
            Ok(Next::Token(tok)) => {
                let el = tok.element;
                let text: String = src
                    .get(el.start..el.end)
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|&c| char::from_u32(c))
                    .collect();
                match el.kind {
                    ElementKind::Punctuator if text == "{" => braces.push(false),
                    ElementKind::Template(TemplateKind::Head) => braces.push(true),
                    ElementKind::RightBracePunctuator
                    | ElementKind::Template(TemplateKind::Tail) => {
                        braces.pop();
                    }
                    _ => {}
                }
                let units = match el.value {
                    Value::String { units } => Some(units),
                    _ => None,
                };
                pos = el.end;
                out.push(Tok {
                    kind: el.kind,
                    text,
                    units,
                });
            }
            Err(_) => return Err(format!("lexical error at {pos}")),
        }
    }
}

/// What a unit expects.
enum Want {
    Reject,
    Accept,
    String(Vec<u16>),
    Number(f64),
    Bool(bool),
    Null,
}

/// One `JSON.parse` call with a literal text.
struct Unit {
    text: Vec<u16>,
    want: Want,
}

fn is(t: Option<&Tok>, s: &str) -> bool {
    t.is_some_and(|t| t.text == s)
}

/// A JavaScript numeric literal's value, where Rust reads it the same way
/// (decimal digits, `.`, an exponent); `None` otherwise.
fn number_value(text: &str) -> Option<f64> {
    if text
        .chars()
        .all(|c| c.is_ascii_digit() || matches!(c, '.' | 'e' | 'E' | '+' | '-'))
    {
        text.parse().ok()
    } else {
        None
    }
}

/// The expected value `V` of `assert.sameValue(JSON.parse(S), V`, from the
/// tokens after the call's `)`.
fn same_value(toks: &[Tok], i: usize) -> Option<Want> {
    let (neg, j) = if is(toks.get(i), "-") {
        (true, i.checked_add(1)?)
    } else {
        (false, i)
    };
    let v = toks.get(j)?;
    let after = toks.get(j.checked_add(1)?)?;
    if !matches!(after.text.as_str(), "," | ")") {
        return None;
    }
    match (v.kind, neg) {
        (ElementKind::StringLiteral, false) => v.units.clone().map(Want::String),
        (ElementKind::NumericLiteral, _) => {
            number_value(&v.text).map(|x| Want::Number(if neg { -x } else { x }))
        }
        (ElementKind::IdentifierName, false) => match v.text.as_str() {
            "true" => Some(Want::Bool(true)),
            "false" => Some(Want::Bool(false)),
            "null" => Some(Want::Null),
            _ => None,
        },
        _ => None,
    }
}

/// Every `JSON.parse` call with a literal text in `toks`.
fn units(toks: &[Tok]) -> Vec<Unit> {
    let mut out = Vec::new();
    // The paren depths at which an `assert.throws(SyntaxError, ` began.
    let mut throws: Vec<usize> = Vec::new();
    let mut depth: usize = 0;
    for (i, t) in toks.iter().enumerate() {
        let at = |k: usize| i.checked_add(k).and_then(|j| toks.get(j));
        match t.text.as_str() {
            "(" => depth = depth.saturating_add(1),
            ")" => {
                depth = depth.saturating_sub(1);
                if throws.last() == Some(&depth) {
                    throws.pop();
                }
            }
            "assert"
                if is(at(1), ".")
                    && is(at(2), "throws")
                    && is(at(3), "(")
                    && is(at(4), "SyntaxError")
                    && is(at(5), ",") =>
            {
                throws.push(depth);
            }
            "JSON" if is(at(1), ".") && is(at(2), "parse") && is(at(3), "(") => {
                let Some(text) = at(4)
                    .filter(|s| s.kind == ElementKind::StringLiteral)
                    .and_then(|s| s.units.clone())
                else {
                    continue;
                };
                let close = at(5);
                if !(is(close, ")") || is(close, ",")) {
                    continue;
                }
                let want = if !throws.is_empty() {
                    Want::Reject
                } else {
                    // `assert . sameValue ( JSON . parse ( S ) , V`
                    let back = |k: usize| i.checked_sub(k).and_then(|j| toks.get(j));
                    let in_same_value = is(back(1), "(")
                        && is(back(2), "sameValue")
                        && is(back(3), ".")
                        && is(back(4), "assert");
                    if in_same_value && is(close, ")") && is(at(6), ",") {
                        i.checked_add(7)
                            .and_then(|j| same_value(toks, j))
                            .unwrap_or(Want::Accept)
                    } else {
                        Want::Accept
                    }
                };
                out.push(Unit { text, want });
            }
            _ => {}
        }
    }
    out
}

/// The JSON text's code points: its UTF-16 units decoded, a lone surrogate
/// kept as itself.
fn code_points(units: &[u16]) -> Vec<u32> {
    char::decode_utf16(units.iter().copied())
        .map(|r| match r {
            Ok(c) => u32::from(c),
            Err(e) => u32::from(e.unpaired_surrogate()),
        })
        .collect()
}

/// Whether the parser's answer is what the unit wants.
fn judge(unit: &Unit) -> bool {
    let got = parse(&code_points(&unit.text));
    match (&unit.want, got) {
        (Want::Reject, r) => r.is_none(),
        (_, None) => false,
        (Want::Accept, Some(_)) => true,
        (Want::String(s), Some(Json::String(u))) => *s == u,
        (Want::Number(x), Some(Json::Number(t))) => {
            let text: String = t.iter().filter_map(|&c| char::from_u32(c)).collect();
            text.parse::<f64>()
                .is_ok_and(|y| y == *x && y.is_sign_negative() == x.is_sign_negative())
        }
        (Want::Bool(b), Some(Json::Bool(c))) => *b == c,
        (Want::Null, Some(Json::Null)) => true,
        _ => false,
    }
}

fn read(path: &Path) -> Result<Vec<u32>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(text.chars().map(u32::from).collect())
}

#[test]
#[cfg_attr(miri, ignore = "reads files")]
fn json_parse_literal_texts() -> Result<(), String> {
    assert_eq!(TREE_SHA256.len(), 64);
    let cases: Vec<&Case> = TEST262.iter().filter(|c| c.path.starts_with(DIR)).collect();
    assert!(!cases.is_empty(), "built-ins/JSON/parse is not vendored");
    // The table's other columns: none of these is a module, a negative test
    // or marked as outside the edition, so every one is read here.
    for c in &cases {
        assert!(!c.flags.contains(&"module"), "{}: a module", c.path);
        assert!(c.negative.is_none(), "{}: a negative test", c.path);
        assert!(
            c.includes.iter().chain(c.features).all(|s| !s.is_empty()),
            "{}: an empty tag",
            c.path
        );
        if let Expect::Fail(reason) = c.expect {
            return Err(format!(
                "{}: marked as an expected failure ({reason})",
                c.path
            ));
        }
        assert!(matches!(c.expect, Expect::Run));
    }
    let (mut pass, mut xfail, mut total, mut without) = (0u64, 0u64, 0u64, 0usize);
    let mut fail: Vec<String> = Vec::new();
    let mut seen: Vec<(&str, String)> = Vec::new();
    // Units that must be rejected, accepted, accepted with a value.
    let mut kinds = [0u64; 3];
    for case in &cases {
        let src = read(&test_root().join(case.path))?;
        let toks = tokens(&src).map_err(|e| format!("{}: {e}", case.path))?;
        let found = units(&toks);
        if found.is_empty() {
            without = without.saturating_add(1);
        }
        for unit in &found {
            total = total.saturating_add(1);
            let k = match unit.want {
                Want::Reject => 0,
                Want::Accept => 1,
                _ => 2,
            };
            if let Some(n) = kinds.get_mut(k) {
                *n = n.saturating_add(1);
            }
            let shown = String::from_utf16_lossy(&unit.text);
            let file = case.path.strip_prefix(DIR).unwrap_or(case.path);
            let listed = EXPECTED_FAILURES
                .iter()
                .find(|(f, t, _)| *f == file && *t == shown);
            match (judge(unit), listed) {
                (true, None) => pass = pass.saturating_add(1),
                (false, Some((_, _, reason))) => {
                    assert!(!reason.is_empty());
                    xfail = xfail.saturating_add(1);
                    seen.push((file, shown));
                }
                (true, Some(_)) => fail.push(format!(
                    "{file} {shown:?}: listed as an expected failure, but passes"
                )),
                (false, None) => {
                    let what = match unit.want {
                        Want::Reject => "should be rejected",
                        Want::Accept => "should be accepted",
                        _ => "should be accepted with the asserted value",
                    };
                    fail.push(format!("{file} {shown:?}: {what}"));
                }
            }
        }
    }
    let stale: Vec<String> = EXPECTED_FAILURES
        .iter()
        .filter(|(f, t, _)| !seen.iter().any(|(sf, st)| sf == f && st == t))
        .filter(|(f, t, _)| {
            !fail
                .iter()
                .any(|m| m.starts_with(&format!("{f} {:?}", t.to_string())))
        })
        .map(|(f, t, _)| format!("{f} {t:?}"))
        .collect();
    println!(
        "{} files of built-ins/JSON/parse, {without} with no JSON.parse call on a literal text",
        cases.len()
    );
    let [rejects, accepts, values] = kinds;
    println!(
        "units: {rejects} to reject, {accepts} to accept, {values} to accept with an asserted value"
    );
    println!(
        "clazel-conformance: suite=\"Test262 built-ins/JSON/parse literal texts\" pass={pass} xfail={xfail} fail={} total={total}",
        fail.len()
    );
    assert_eq!(
        pass.saturating_add(xfail)
            .saturating_add(u64::try_from(fail.len()).unwrap_or(u64::MAX)),
        total,
        "the counts do not add up"
    );
    assert!(stale.is_empty(), "listed, but no such unit: {stale:?}");
    assert!(total > 0, "no units");
    assert!(
        fail.is_empty(),
        "{} unexpected results:\n{}",
        fail.len(),
        fail.join("\n")
    );
    Ok(())
}
