//! The lexer against another engine: V8 (Node.js), on every short source
//! text of four families of tokens (docs/VERIFICATION.md, "Trust without
//! reviewers", item 1: "diffed against independent engines").
//!
//! `tests/v8/values.txt` is V8's verdict on 105,904 texts, written by
//! `tests/v8/generate.mjs` (run by hand with Node.js, never in CI; the file's
//! first line names the Node.js and V8 versions). The texts are every
//! sequence of a family's first code point and up to three or four code
//! points of a small alphabet chosen for the family's grammar (quotes,
//! backslashes, `u`, `x`, braces, hex and octal digits, line terminators,
//! separators, the code points that are `ID_Continue` but not `ID_Start`),
//! plus a fixed list of longer texts (escapes of four or more digits, the
//! code point bound, surrogates, line continuations, trailing comments). For
//! each, V8 says whether the text is exactly one token of the family
//! followed by nothing but trivia, and the token's value. The script's header
//! says how V8 is asked without a tokenizer (an object literal's property
//! name, or a tagged template whose tag counts its calls).
//!
//! This test asks [`next_token`] the same question: at position 0 the token
//! is of the family's kind, and the next token after it is the end of the
//! text. Then it compares the values:
//!
//! - **"V8 string literals"**: a `StringLiteral`, and its SV (§12.9.4.2) as
//!   UTF-16 code units is the property key V8 made from it;
//! - **"V8 identifier names"**: an `IdentifierName`, and its code points
//!   (§12.7.1.2, escapes resolved), as UTF-16, are the key;
//! - **"V8 numeric literals"**: a `NumericLiteral`, a BigInt exactly when V8's
//!   value is one, and `legacy` (a `LegacyOctalIntegerLiteral` or
//!   `NonOctalDecimalIntegerLiteral`, a Syntax Error in strict mode code,
//!   §12.9.3.1) exactly when V8 compiles it in sloppy mode and not in strict
//!   mode;
//! - **"V8 templates"**: a `NoSubstitutionTemplate`, with V8's TV (§12.9.6.1;
//!   *undefined* for an invalid escape) and TRV (§12.9.6.2).
//!
//! Each text is one unit, and the two engines must agree on all of it: that
//! it is a token, and its value. Regular expression literals are not here:
//! V8 rejects a literal whose pattern is invalid (an early error), which is
//! not the lexer's to judge (`clazel-js-regexp` parses the body).
//!
//! The Unicode code points of the identifier alphabet were assigned before
//! Unicode 6, so the difference between V8's Unicode version and the
//! lexer's (18.0.0) does not reach them.

use clazel_js_lexer::api::{Element, Next, Value};
use clazel_js_lexer::exec::next_token;
use clazel_js_lexer::spec::{ElementKind, Goal, TemplateKind};

const VALUES: &str = include_str!("v8/values.txt");

/// The texts as V8 judged them, and how many of each family.
const EXPECTED_LINES: usize = 105_904;

/// Under Miri, how many lines are checked: lines at evenly spaced byte
/// offsets of the fixture. Even walking the 2.4 MB file line by line takes
/// Miri minutes, so it reads only around those offsets; the full file runs
/// in the normal test job.
const MIRI_SAMPLES: usize = 1500;

fn parse_hex(field: &str) -> Result<Vec<u32>, String> {
    if field == "." {
        return Ok(Vec::new());
    }
    field
        .split(',')
        .map(|h| u32::from_str_radix(h, 16).map_err(|e| format!("{h:?}: {e}")))
        .collect()
}

fn to_units(cps: &[u32]) -> Vec<u16> {
    let mut out = Vec::new();
    for &c in cps {
        match char::from_u32(c) {
            Some(ch) => {
                let mut buf = [0u16; 2];
                out.extend_from_slice(ch.encode_utf16(&mut buf));
            }
            // A lone surrogate is one code unit.
            None => out.push(u16::try_from(c).unwrap_or(0xFFFD)),
        }
    }
    out
}

fn units_of(field: &str) -> Result<Vec<u16>, String> {
    parse_hex(field)?
        .into_iter()
        .map(|u| u16::try_from(u).map_err(|e| format!("{u:x}: {e}")))
        .collect()
}

/// The token at 0 when it is the only token of `src` (trivia may follow).
fn whole(src: &[u32]) -> Option<Element> {
    match next_token(src, 0, Goal::InputElementDiv, true) {
        Ok(Next::Token(t)) => match next_token(src, t.element.end, Goal::InputElementDiv, true) {
            Ok(Next::Eof { .. }) => Some(t.element),
            _ => None,
        },
        _ => None,
    }
}

/// What our lexer says, in the fixture's verdict format.
fn ours(family: &str, src: &[u32]) -> String {
    let Some(el) = whole(src) else {
        return "err".to_owned();
    };
    let hex = |us: &[u16]| {
        if us.is_empty() {
            ".".to_owned()
        } else {
            us.iter()
                .map(|u| format!("{u:x}"))
                .collect::<Vec<_>>()
                .join(",")
        }
    };
    match (family, el.kind, &el.value) {
        ("str", ElementKind::StringLiteral, Value::String { units }) => {
            format!("ok {}", hex(units))
        }
        ("id", ElementKind::IdentifierName, Value::Name { code_points, .. }) => {
            format!("ok {}", hex(&to_units(code_points)))
        }
        ("num", ElementKind::NumericLiteral, Value::Numeric { bigint, legacy }) => {
            format!(
                "ok bigint={} legacy={}",
                u8::from(*bigint),
                u8::from(*legacy)
            )
        }
        (
            "tpl",
            ElementKind::Template(TemplateKind::NoSubstitution),
            Value::Template { cooked, raw },
        ) => format!(
            "ok {} {}",
            cooked.as_deref().map_or_else(|| "-".to_owned(), hex),
            hex(raw)
        ),
        // Another kind of token (`.` is a punctuator): not one of the family.
        _ => "err".to_owned(),
    }
}

/// One family's tally.
#[derive(Default)]
struct Tally {
    pass: u64,
    total: u64,
    fail: Vec<String>,
}

/// One line of the fixture: the family, the source text, V8's verdict.
type Line = (&'static str, Vec<u32>, &'static str);

/// The fixture's lines after the header: all of them, or under Miri the
/// line that starts after each of [`MIRI_SAMPLES`] evenly spaced offsets.
fn lines() -> Result<Vec<&'static str>, String> {
    let header = VALUES.lines().next().ok_or("empty fixture")?;
    if !header.starts_with("# node ") {
        return Err(format!("first line is not the version header: {header:?}"));
    }
    if !cfg!(miri) {
        return Ok(VALUES.lines().skip(1).collect());
    }
    let bytes = VALUES.as_bytes();
    let mut out = Vec::new();
    for k in 0..MIRI_SAMPLES {
        let at = (bytes.len() / MIRI_SAMPLES).saturating_mul(k);
        let Some(nl) = bytes
            .get(at..)
            .and_then(|b| b.iter().position(|&c| c == b'\n'))
        else {
            continue;
        };
        let start = at.saturating_add(nl).saturating_add(1);
        let rest = VALUES.get(start..).unwrap_or("");
        if let Some(line) = rest.split('\n').next().filter(|l| !l.is_empty()) {
            out.push(line);
        }
    }
    Ok(out)
}

/// Checks the shape of each line (and that the verdicts' values parse), and
/// returns `(family, source, verdict)` for each.
fn cases(lines: &[&'static str]) -> Result<Vec<Line>, String> {
    let mut out = Vec::new();
    for &line in lines {
        let mut parts = line.splitn(3, ' ');
        let (Some(family), Some(src), Some(verdict)) = (parts.next(), parts.next(), parts.next())
        else {
            return Err(format!("malformed line {line:?}"));
        };
        if !["str", "id", "num", "tpl"].contains(&family) {
            return Err(format!("unknown family in {line:?}"));
        }
        if verdict != "err" {
            let rest = verdict
                .strip_prefix("ok ")
                .ok_or_else(|| format!("bad verdict in {line:?}"))?;
            if family == "tpl" {
                let (cooked, raw) = rest
                    .split_once(' ')
                    .ok_or_else(|| format!("bad verdict in {line:?}"))?;
                if cooked != "-" {
                    units_of(cooked)?;
                }
                units_of(raw)?;
            } else if family != "num" {
                units_of(rest)?;
            }
        }
        out.push((family, parse_hex(src)?, verdict));
    }
    Ok(out)
}

#[test]
fn lexer_agrees_with_v8() -> Result<(), String> {
    let lines = lines()?;
    if !cfg!(miri) {
        assert_eq!(lines.len(), EXPECTED_LINES, "the fixture's size changed");
    }
    let all = cases(&lines)?;
    let families = [
        ("str", "V8 string literals"),
        ("id", "V8 identifier names"),
        ("num", "V8 numeric literals"),
        ("tpl", "V8 templates"),
    ];
    let mut tallies: Vec<Tally> = families.iter().map(|_| Tally::default()).collect();
    for (family, src, verdict) in &all {
        let Some(i) = families.iter().position(|(f, _)| f == family) else {
            return Err(format!("unknown family {family}"));
        };
        let Some(t) = tallies.get_mut(i) else {
            return Err(format!("no tally for {family}"));
        };
        t.total += 1;
        let got = ours(family, src);
        if got == *verdict {
            t.pass += 1;
        } else {
            let text: String = src
                .iter()
                .map(|&c| match char::from_u32(c) {
                    Some(ch) if !ch.is_control() => ch.to_string(),
                    _ => format!("\\u{{{c:x}}}"),
                })
                .collect();
            t.fail.push(format!(
                "{family} {text:?}: V8 says {verdict}, the lexer {got}"
            ));
        }
    }
    for ((_, name), t) in families.iter().zip(&tallies) {
        println!(
            "clazel-conformance: suite=\"{name}\" pass={} xfail=0 fail={} total={}",
            t.pass,
            t.fail.len(),
            t.total
        );
    }
    for ((_, name), t) in families.iter().zip(&tallies) {
        assert!(t.total > 0, "{name}: no cases");
        assert!(
            t.fail.is_empty(),
            "{name}: {} disagreements with V8:\n{}",
            t.fail.len(),
            t.fail.join("\n")
        );
    }
    Ok(())
}
