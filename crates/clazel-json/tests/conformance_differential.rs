//! The parser against another engine: `serde_json` (docs/VERIFICATION.md,
//! "Trust without reviewers", item 1: "diffed against independent engines").
//! `serde_json` is a dev-dependency only (docs/DEPENDENCIES.md); it was
//! written from RFC 8259, by other people, for Rust's serde.
//!
//! Each unit is one text. The two parsers must agree on whether it is a JSON
//! text, and on its value, compared as `serde_json::Value`s: [`to_serde`]
//! turns our tree into one, strings through UTF-16, numbers through Rust's
//! correctly rounded `f64` parsing of their source text (`serde_json`'s
//! `float_roundtrip` feature makes its own parsing correctly rounded too),
//! objects through `serde_json::Map`, where a later duplicate key replaces
//! an earlier one (as in `JSON.parse`'s result).
//!
//! - **"serde_json differential: every text of up to 4 characters"**: every
//!   string of up to four characters over an alphabet of 21 that has every
//!   structural character, `"`, `\`, digits, `-`, `+`, `.`, `e`, `E`, `u`,
//!   `n`, white space and a control character (204,205 texts).
//! - **"serde_json differential: random values"**: 10,000 texts printed
//!   from random values (strings with every escape, numbers in every form,
//!   arrays and objects up to depth 6, random white space), and each of them
//!   with one character replaced, deleted or inserted at a random position
//!   (20,000 texts).
//!
//! Where the engines disagree by design, a text is an expected failure
//! (`xfail`), with the reason, decided from our parse (never from
//! `serde_json`'s error message), and only when `serde_json` rejects it:
//!
//! - [`LONE_SURROGATE`]: our value has a string with a lone surrogate (a
//!   `\u` escape of one), which JSON texts may have and `JSON.parse` keeps,
//!   but a Rust `String` cannot hold;
//! - [`OUT_OF_RANGE`]: our value has a number whose magnitude rounds to
//!   infinity (`1e400`), which ECMA-404 allows and `JSON.parse` reads as
//!   `Infinity`, but `serde_json` rejects.
//!
//! `serde_json` also refuses nesting deeper than 128 (we allow 512,
//! phase-7.md 7.11; `tests/behaviour.rs` checks our bound); the random
//! values are at most 6 deep and the short texts cannot nest that far, so
//! that difference is not reached.

use clazel_json::parse::parse;
use clazel_json::tree::Json;
use serde_json::{Map, Number, Value};

/// Every this many texts under Miri, which interprets every step: one in
/// 400 of the four-character texts, one in 100 of the random ones (about a
/// minute in all). The full corpora run in the normal test job.
const STRIDE_SHORT: usize = if cfg!(miri) { 400 } else { 1 };
const STRIDE_RANDOM: usize = if cfg!(miri) { 100 } else { 1 };

/// Our tree as a `serde_json::Value`; `None` if it holds something a
/// `serde_json::Value` cannot (a lone surrogate, an infinite number).
fn to_serde(j: &Json) -> Option<Value> {
    Some(match j {
        Json::Null => Value::Null,
        Json::Bool(b) => Value::Bool(*b),
        Json::Number(t) => {
            let text: String = t.iter().filter_map(|&c| char::from_u32(c)).collect();
            let f: f64 = text.parse().ok()?;
            Value::Number(Number::from_f64(f)?)
        }
        Json::String(u) => Value::String(String::from_utf16(u).ok()?),
        Json::Array(items) => Value::Array(items.iter().map(to_serde).collect::<Option<_>>()?),
        Json::Object(members) => {
            let mut m = Map::new();
            for member in members {
                m.insert(
                    String::from_utf16(&member.key).ok()?,
                    to_serde(&member.value)?,
                );
            }
            Value::Object(m)
        }
    })
}

/// `serde_json`'s value with every number as an `f64`, so that `1`, `1.0`
/// and `1e0` compare equal, as they do as JavaScript Numbers.
fn normalize(v: Value) -> Option<Value> {
    Some(match v {
        Value::Number(n) => Value::Number(Number::from_f64(n.as_f64()?)?),
        Value::Array(items) => {
            Value::Array(items.into_iter().map(normalize).collect::<Option<_>>()?)
        }
        Value::Object(m) => {
            let mut out = Map::new();
            for (k, v) in m {
                out.insert(k, normalize(v)?);
            }
            Value::Object(out)
        }
        other => other,
    })
}

const LONE_SURROGATE: &str = "a string with a lone surrogate, which a Rust String cannot hold";
const OUT_OF_RANGE: &str = "a number beyond the f64 range, which JSON.parse reads as Infinity";

/// Why our value is one `serde_json` cannot represent, if it is.
fn unrepresentable(j: &Json) -> Option<&'static str> {
    match j {
        Json::Null | Json::Bool(_) => None,
        Json::Number(t) => {
            let text: String = t.iter().filter_map(|&c| char::from_u32(c)).collect();
            match text.parse::<f64>() {
                Ok(f) if f.is_infinite() => Some(OUT_OF_RANGE),
                _ => None,
            }
        }
        Json::String(u) => String::from_utf16(u).is_err().then_some(LONE_SURROGATE),
        Json::Array(items) => items.iter().find_map(unrepresentable),
        Json::Object(members) => members.iter().find_map(|m| {
            if String::from_utf16(&m.key).is_err() {
                Some(LONE_SURROGATE)
            } else {
                unrepresentable(&m.value)
            }
        }),
    }
}

/// How the two engines compare on one text.
enum Outcome {
    Agree,
    Expected(&'static str),
    Disagree(String),
}

/// Compares the two engines on `text`.
fn compare(text: &str) -> Outcome {
    let cps: Vec<u32> = text.chars().map(u32::from).collect();
    let ours = parse(&cps);
    let theirs = serde_json::from_str::<Value>(text);
    match (ours, theirs) {
        (None, Err(_)) => Outcome::Agree,
        (Some(j), Err(e)) => match unrepresentable(&j) {
            Some(reason) => Outcome::Expected(reason),
            None => Outcome::Disagree(format!("{text:?}: we accept, serde_json rejects ({e})")),
        },
        (None, Ok(v)) => Outcome::Disagree(format!("{text:?}: we reject, serde_json accepts {v}")),
        (Some(j), Ok(v)) => match (to_serde(&j), normalize(v.clone())) {
            (Some(ours), Some(theirs)) if ours == theirs => Outcome::Agree,
            (ours, theirs) => Outcome::Disagree(format!(
                "{text:?}: we read {ours:?}, serde_json {theirs:?} (from {v})"
            )),
        },
    }
}

#[derive(Default)]
struct Tally {
    pass: u64,
    xfail: u64,
    total: u64,
    fail: Vec<String>,
}

impl Tally {
    fn run(&mut self, text: &str) {
        self.total = self.total.saturating_add(1);
        match compare(text) {
            Outcome::Agree => self.pass = self.pass.saturating_add(1),
            Outcome::Expected(reason) => {
                assert!(!reason.is_empty());
                self.xfail = self.xfail.saturating_add(1);
            }
            Outcome::Disagree(e) => self.fail.push(e),
        }
    }

    fn report(&self, name: &str) {
        println!(
            "clazel-conformance: suite=\"{name}\" pass={} xfail={} fail={} total={}",
            self.pass,
            self.xfail,
            self.fail.len(),
            self.total
        );
        assert!(self.total > 0, "{name}: no cases");
        assert_eq!(
            self.pass
                .saturating_add(self.xfail)
                .saturating_add(u64::try_from(self.fail.len()).unwrap_or(u64::MAX)),
            self.total,
            "{name}: the counts do not add up"
        );
        assert!(
            self.fail.is_empty(),
            "{name}: {} disagreements:\n{}",
            self.fail.len(),
            self.fail
                .iter()
                .take(50)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}

const ALPHABET: &[char] = &[
    '[', ']', '{', '}', ',', ':', '"', '\\', '0', '1', '9', '-', '+', '.', 'e', 'E', 'u', 'n', ' ',
    '\n', '\u{1}',
];

#[test]
fn every_short_text() {
    let mut t = Tally::default();
    let n = ALPHABET.len();
    let mut index: usize = 0;
    let mut buf = String::new();
    for len in 0..=4u32 {
        let count = n.pow(len);
        for mut k in 0..count {
            index = index.wrapping_add(1);
            if !index.is_multiple_of(STRIDE_SHORT) {
                continue;
            }
            buf.clear();
            for _ in 0..len {
                buf.push(ALPHABET.get(k % n).copied().unwrap_or(' '));
                k /= n;
            }
            t.run(&buf);
        }
    }
    t.report("serde_json differential: every text of up to 4 characters");
}

/// A small fixed-seed generator (xorshift64*), so the corpus is the same on
/// every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        let m = u64::try_from(n).unwrap_or(1);
        usize::try_from(self.next().checked_rem(m).unwrap_or(0)).unwrap_or(0)
    }

    fn pick<T: Copy>(&mut self, items: &[T], default: T) -> T {
        items
            .get(self.below(items.len()))
            .copied()
            .unwrap_or(default)
    }
}

fn ws(r: &mut Rng, out: &mut String) {
    for _ in 0..r.below(3) {
        out.push(r.pick(&[' ', '\t', '\n', '\r'], ' '));
    }
}

fn digits(r: &mut Rng, out: &mut String, max: usize) {
    for _ in 0..=r.below(max) {
        out.push(r.pick(&['0', '1', '2', '5', '7', '9'], '0'));
    }
}

fn number(r: &mut Rng, out: &mut String) {
    if r.below(3) == 0 {
        out.push('-');
    }
    if r.below(3) == 0 {
        out.push('0');
    } else {
        out.push(r.pick(&['1', '3', '9'], '1'));
        let max = if r.below(8) == 0 { 25 } else { 6 };
        digits(r, out, max);
    }
    if r.below(3) == 0 {
        out.push('.');
        digits(r, out, 6);
    }
    if r.below(4) == 0 {
        out.push(r.pick(&['e', 'E'], 'e'));
        match r.below(3) {
            0 => out.push('+'),
            1 => out.push('-'),
            _ => {}
        }
        digits(r, out, 2);
    }
}

fn string(r: &mut Rng, out: &mut String) {
    out.push('"');
    for _ in 0..r.below(6) {
        match r.below(8) {
            0 => {
                out.push('\\');
                out.push(r.pick(&['"', '\\', '/', 'b', 'f', 'n', 'r', 't'], 'n'));
            }
            1 => {
                // A `\u` escape of a scalar value, or of a surrogate pair.
                let c = r.pick(
                    &[0x0041u32, 0x00e9, 0x0000, 0x001f, 0x2028, 0xffff, 0x1f600],
                    0x41,
                );
                let mut units = [0u16; 2];
                let s = char::from_u32(c).unwrap_or('A').encode_utf16(&mut units);
                for u in s.iter() {
                    out.push_str(&format!("\\u{u:04x}"));
                }
            }
            2 => out.push(r.pick(&['\u{e9}', '\u{2028}', '\u{1f600}', '\u{7f}'], 'x')),
            _ => out.push(r.pick(&['a', 'b', ' ', '0', '\''], 'a')),
        }
    }
    out.push('"');
}

fn value(r: &mut Rng, out: &mut String, depth: u32) {
    ws(r, out);
    let k = if depth >= 6 { r.below(4) } else { r.below(7) };
    match k {
        0 => out.push_str(r.pick(&["null", "true", "false"], "null")),
        1 => number(r, out),
        2 | 3 => string(r, out),
        4 | 5 => {
            out.push('[');
            for i in 0..r.below(4) {
                if i > 0 {
                    out.push(',');
                }
                value(r, out, depth.saturating_add(1));
            }
            ws(r, out);
            out.push(']');
        }
        _ => {
            out.push('{');
            for i in 0..r.below(4) {
                if i > 0 {
                    out.push(',');
                }
                ws(r, out);
                string(r, out);
                ws(r, out);
                out.push(':');
                value(r, out, depth.saturating_add(1));
            }
            ws(r, out);
            out.push('}');
        }
    }
    ws(r, out);
}

/// One character of `text` replaced, deleted, or a character inserted.
fn damage(r: &mut Rng, text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let at = r.below(chars.len().saturating_add(1));
    let c = r.pick(ALPHABET, ' ');
    let mut out: Vec<char> = Vec::with_capacity(chars.len().saturating_add(1));
    for (i, &ch) in chars.iter().enumerate() {
        if i == at {
            match r.below(3) {
                0 => out.push(c),
                1 => {}
                _ => {
                    out.push(c);
                    out.push(ch);
                }
            }
        } else {
            out.push(ch);
        }
    }
    if at == chars.len() {
        out.push(c);
    }
    out.into_iter().collect()
}

#[test]
fn random_values() {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let mut t = Tally::default();
    for i in 0..10_000usize {
        let mut text = String::new();
        value(&mut r, &mut text, 0);
        let damaged = damage(&mut r, &text);
        if i.is_multiple_of(STRIDE_RANDOM) {
            t.run(&text);
            t.run(&damaged);
        }
    }
    t.report("serde_json differential: random values");
}
