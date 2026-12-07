// crates/clazel-js-lexer/tests/v8/generate.mjs: V8's side of the lexer's
// differential test (tests/conformance_v8.rs).
//
// Run it locally, never in CI (it needs Node.js, which is not a dependency of
// the workspace or of CI), from the repository root:
//
//     node crates/clazel-js-lexer/tests/v8/generate.mjs > crates/clazel-js-lexer/tests/v8/values.txt
//
// It enumerates short source texts, deterministically, in four families
// chosen by their first code point (string literals, identifier names,
// numeric literals, templates without substitutions), plus a fixed list of
// longer ones, and asks V8 whether each text is exactly one token of its
// family (trailing trivia allowed) and, if so, what the token's value is.
// V8 is not asked to tokenize (it exposes no tokenizer); each family puts the
// text where only one token of that family is allowed:
//
// - string literals, identifier names and numeric literals: as the property
//   name of an object literal, `({TEXT\n:0})`, compiled with `new Function`
//   (sloppy mode, so Annex B's legacy forms are allowed). A PropertyName is
//   one IdentifierName, StringLiteral or NumericLiteral (ECMA-262 §13.2.5),
//   so the text compiles exactly when it is one such token followed by
//   nothing but trivia (the line feed ends a trailing `//` comment; the
//   parentheses around the template keep automatic semicolon insertion
//   from ending the expression early). The property's key is the value: the SV of a string,
//   the IdentifierCodePoints of a name (as a String). For a numeric literal,
//   V8 also says whether it is a BigInt (`typeof`) and whether it is a
//   legacy form (it compiles in sloppy mode and not in strict mode).
// - templates: as a tagged template, `(tag TEXT\n)`, where `tag` records each
//   call and returns itself, so `` `a`` `` (two templates) is two calls. The
//   text is one NoSubstitutionTemplate exactly when it compiles and `tag` is
//   called once; the call's strings give the TV (undefined for an invalid
//   escape, which a tagged template allows) and the TRV. The alphabet has
//   no `{`, so no substitution can begin.
//
// Output: one line per text,
//
//     <family> <code points, hex, comma-separated> <verdict>
//
// where the verdict is `err`, or `ok` and the value: for `str` and `id`, the
// value's UTF-16 code units (hex, comma-separated, `.` if empty); for `num`,
// two flags `bigint=0|1 legacy=0|1`; for `tpl`, the TV's code units (or `-`
// for undefined) and the TRV's code units. Lines starting `#` are comments;
// the first records the Node.js and V8 versions.

function hex(cps) {
  return cps.length === 0 ? '.' : cps.map((c) => c.toString(16)).join(',');
}

function units(s) {
  const out = [];
  for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i));
  return out;
}

function text(cps) {
  return String.fromCodePoint(...cps);
}

// Every sequence of one of `first` followed by up to `n` of `rest`, shortest
// first, in the order of the alphabets.
function* enumerate(first, rest, n) {
  for (const f of first) {
    let level = [[f]];
    for (let len = 0; len <= n; len++) {
      yield* level;
      if (len === n) break;
      const next = [];
      for (const cur of level) for (const r of rest) next.push([...cur, r]);
      level = next;
    }
  }
}

const cp = (s) => [...s].map((c) => c.codePointAt(0));

function propertyName(cps) {
  try {
    const f = new Function('return ({' + text(cps) + '\n:0})');
    const keys = Reflect.ownKeys(f());
    if (keys.length !== 1 || typeof keys[0] !== 'string') return null;
    return keys[0];
  } catch {
    return null;
  }
}

function strVerdict(cps) {
  const k = propertyName(cps);
  return k === null ? 'err' : 'ok ' + hex(units(k));
}

function numVerdict(cps) {
  const k = propertyName(cps);
  if (k === null) return 'err';
  const v = new Function('return (' + text(cps) + '\n)')();
  const bigint = typeof v === 'bigint' ? 1 : 0;
  let legacy = 0;
  try {
    new Function('"use strict"; return ({' + text(cps) + '\n:0})');
  } catch {
    legacy = 1;
  }
  return `ok bigint=${bigint} legacy=${legacy}`;
}

function tplVerdict(cps) {
  const calls = [];
  const tag = (s) => {
    calls.push(s);
    return tag;
  };
  try {
    new Function('tag', 'return (tag' + text(cps) + '\n)')(tag);
  } catch {
    return 'err';
  }
  if (calls.length !== 1) return 'err';
  const s = calls[0];
  const cooked = s[0] === undefined ? '-' : hex(units(s[0]));
  return 'ok ' + cooked + ' ' + hex(units(s.raw[0]));
}

const LF = 0x0a;
const CR = 0x0d;
const LS = 0x2028;

const out = [];
out.push(`# node ${process.version} v8 ${process.versions.v8}`);

function emit(family, cps, verdict) {
  out.push(`${family} ${hex(cps)} ${verdict}`);
}

// String literals: `"` then up to 4 of 14 code points; `'` then up to 3.
const strRest = [...cp(`"'\\a018xu{}`), LF, CR, LS];
for (const t of enumerate(cp('"'), strRest, 4)) emit('str', t, strVerdict(t));
for (const t of enumerate(cp("'"), strRest, 3)) emit('str', t, strVerdict(t));

// Identifier names: one of 7 starts, then up to 3 of 14 code points.
// U+00E9 is ID_Start; U+0300, U+00B7, U+200C and U+200D are ID_Continue only
// (U+00B7 by Other_ID_Continue); U+2118 is ID_Start by Other_ID_Start.
const idFirst = [...cp('a$_\\'), 0xe9, 0x300, 0x2118];
const idRest = [...cp('a$\\u0{}61'), 0x300, 0xb7, 0x200c, 0x200d, 0x2118];
for (const t of enumerate(idFirst, idRest, 3)) emit('id', t, strVerdict(t));

// Numeric literals: one of 5 starts, then up to 3 of 17 code points; and one
// of 3 starts, then exactly 4 of 8.
const numFirst = cp('0189.');
const numRest = cp('01789._eExbonaf+-');
for (const t of enumerate(numFirst, numRest, 3)) emit('num', t, numVerdict(t));
const numFirst5 = cp('01.');
const numRest5 = cp('018._exn');
for (const t of enumerate(numFirst5, numRest5, 4)) {
  if (t.length === 5) emit('num', t, numVerdict(t));
}

// Templates without substitutions: a backtick, then up to 3 of 13 code points.
const tplRest = [...cp('`\\$a018xu}'), LF, CR, LS];
for (const t of enumerate(cp('`'), tplRest, 3)) emit('tpl', t, tplVerdict(t));

// Longer texts the enumeration cannot reach: escapes with four or more
// digits, surrogates, the code point bound, line continuations, separators.
const longer = {
  str: [
    '"\\u0041"', '"\\u004"', '"\\u{41}"', '"\\u{0000000041}"', '"\\u{10FFFF}"',
    '"\\u{110000}"', '"\\u{}"', '"\\uD800"', '"\\uDC00\\uD800"', '"\\uD83D\\uDE00"',
    '"\\x41"', '"\\x4"', '"\\x4g"', '"\\377"', '"\\400"', '"\\0"', '"\\08"', '"\\09"',
    '"\\8"', '"\\9"', '"\\\r\n"', '"\\ "', '" "', '"\\b\\f\\n\\r\\t\\v"',
    '"\\c"', '"\\\'\\""', "'\\''", '"\\u{D800}"', '"abcdefghijkl"', '"a"/**/',
    '"a"//x', '"a"/*\n*/', '"a" ', '"a"﻿',
  ],
  id: [
    '\\u0061', '\\u0030', '\\u{61}', '\\u{0061}', '\\u{1D400}', '\\u{110000}',
    'a\\u0030', 'a\\u{30}', '\\u0069f', 'yield', '\\u{2118}', 'a\\u200C',
    '\\u200C', '\u{1D400}x', 'x\u{E0100}', '\\u005c', '\\u{}', 'aé̀',
    '\\u{D800}', 'a\\uDC00',
  ],
  num: [
    '0x1F', '0X1f', '0b101', '0B2', '0o17', '0O8', '0x_1', '0x1_f', '1_000_000',
    '1__0', '1_', '0_1', '01_1', '08_1', '1e_1', '1e1_0', '1.0_1', '.0_1', '1n',
    '0x1Fn', '0b1n', '0o7n', '01n', '08n', '1.0n', '1e1n', '9007199254740993n',
    '0.0000001', '1e400', '00', '000', '0008', '0778', '0789', '07.5', '08.5',
    '1E+', '1e-1', '1.e1', '.e1', '0.', '0.e1', '0xg', '1_n', '0n', '1\\u0061',
    '1/**/', '0x1g', '1in', '3in',
  ],
  tpl: [
    '`\\u0041`', '`\\u{41}`', '`\\u{110000}`', '`\\x41`', '`\\x4`', '`\\01`', '`\\0`',
    '`\\8`', '`a\r\nb`', '`a\rb`', '`\\\r\n`', '`$`', '`$$`', '`\\${`', '`\\``',
    '` `', '`\\uD800`', '`\\u{D800}`', '`abcdefgh`', '`\r\r\n`', '`\\\r`',
  ],
};
const verdict = { str: strVerdict, id: strVerdict, num: numVerdict, tpl: tplVerdict };
for (const [family, list] of Object.entries(longer)) {
  for (const s of list) emit(family, cp(s), verdict[family](cp(s)));
}

process.stdout.write(out.join('\n') + '\n');
