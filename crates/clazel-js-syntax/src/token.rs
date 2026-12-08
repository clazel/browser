//! The parser's view of the lexer: one token at a time, with the goal symbol of
//! each token chosen by the parser (ECMA-262 §12: "the syntactic grammar
//! chooses the goal symbol"). Not proof code: the proven part of the parser is
//! [`crate::check`], which the arena the parser builds must pass.

use clazel_js_lexer::api::{Next, Value};
use clazel_js_lexer::exec::next_token;
use clazel_js_lexer::spec::{ElementKind, Goal, TemplateKind};

/// A token, with what the parser reads of it.
#[derive(Clone)]
pub struct Tok {
    /// The lexer's kind of input element.
    pub kind: ElementKind,
    /// The index of its first code point.
    pub start: usize,
    /// One past its last code point.
    pub end: usize,
    /// A line terminator precedes it.
    pub nl: bool,
    /// The end of the source text (no token).
    pub eof: bool,
    /// For a punctuator, its text; for an `IdentifierName` written without
    /// escapes, the word if it is one the parser knows (a reserved or
    /// contextual word); `""` otherwise.
    pub s: &'static str,
    /// For an `IdentifierName` or `PrivateIdentifier`, its code points with
    /// the escapes resolved.
    pub name: Vec<u32>,
    /// [`word`] of [`Self::name`]: the word of [`WORDS`] the resolved name
    /// is, escaped or not, `""` if none. The parser reads the name only
    /// through this (whether it is reserved, `yield` or `await`).
    pub word: &'static str,
    /// An `IdentifierName` or `PrivateIdentifier` with a `UnicodeEscapeSequence`.
    pub escaped: bool,
    /// A `NumericLiteral` that is a BigInt.
    pub bigint: bool,
    /// A `NumericLiteral` that is legacy octal or `NonOctalDecimalIntegerLiteral`.
    pub legacy: bool,
    /// A template component with an undefined TV.
    pub invalid_escape: bool,
}

/// The words the parser compares tokens with.
pub const WORDS: &[&str] = &[
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "import",
    "in",
    "instanceof",
    "new",
    "null",
    "return",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
    "let",
    "static",
    "async",
    "of",
    "get",
    "set",
    "from",
    "as",
    "target",
    "meta",
    "implements",
    "interface",
    "package",
    "private",
    "protected",
    "public",
    "eval",
    "arguments",
    "constructor",
    "prototype",
    "__proto__",
];

/// The punctuators.
pub const PUNCTS: &[&str] = &[
    "{", "(", ")", "[", "]", ".", "...", ";", ",", "<", ">", "<=", ">=", "==", "!=", "===", "!==",
    "+", "-", "*", "%", "**", "++", "--", "<<", ">>", ">>>", "&", "|", "^", "!", "~", "&&", "||",
    "??", "?", "?.", ":", "=", "+=", "-=", "*=", "%=", "**=", "<<=", ">>=", ">>>=", "&=", "|=",
    "^=", "&&=", "||=", "??=", "=>", "/", "/=", "}",
];

/// The word of [`WORDS`] that `text` is, `""` if none: the entry of [`WORDS`] with
/// those code points (`tests/parser.rs` checks every entry), written as one
/// `match` on the code points, with no loop for a Kani harness to unwind once
/// per word.
pub fn word(text: &[u32]) -> &'static str {
    match text {
        [0x61, 0x77, 0x61, 0x69, 0x74] => "await",
        [0x62, 0x72, 0x65, 0x61, 0x6B] => "break",
        [0x63, 0x61, 0x73, 0x65] => "case",
        [0x63, 0x61, 0x74, 0x63, 0x68] => "catch",
        [0x63, 0x6C, 0x61, 0x73, 0x73] => "class",
        [0x63, 0x6F, 0x6E, 0x73, 0x74] => "const",
        [0x63, 0x6F, 0x6E, 0x74, 0x69, 0x6E, 0x75, 0x65] => "continue",
        [0x64, 0x65, 0x62, 0x75, 0x67, 0x67, 0x65, 0x72] => "debugger",
        [0x64, 0x65, 0x66, 0x61, 0x75, 0x6C, 0x74] => "default",
        [0x64, 0x65, 0x6C, 0x65, 0x74, 0x65] => "delete",
        [0x64, 0x6F] => "do",
        [0x65, 0x6C, 0x73, 0x65] => "else",
        [0x65, 0x6E, 0x75, 0x6D] => "enum",
        [0x65, 0x78, 0x70, 0x6F, 0x72, 0x74] => "export",
        [0x65, 0x78, 0x74, 0x65, 0x6E, 0x64, 0x73] => "extends",
        [0x66, 0x61, 0x6C, 0x73, 0x65] => "false",
        [0x66, 0x69, 0x6E, 0x61, 0x6C, 0x6C, 0x79] => "finally",
        [0x66, 0x6F, 0x72] => "for",
        [0x66, 0x75, 0x6E, 0x63, 0x74, 0x69, 0x6F, 0x6E] => "function",
        [0x69, 0x66] => "if",
        [0x69, 0x6D, 0x70, 0x6F, 0x72, 0x74] => "import",
        [0x69, 0x6E] => "in",
        [0x69, 0x6E, 0x73, 0x74, 0x61, 0x6E, 0x63, 0x65, 0x6F, 0x66] => "instanceof",
        [0x6E, 0x65, 0x77] => "new",
        [0x6E, 0x75, 0x6C, 0x6C] => "null",
        [0x72, 0x65, 0x74, 0x75, 0x72, 0x6E] => "return",
        [0x73, 0x75, 0x70, 0x65, 0x72] => "super",
        [0x73, 0x77, 0x69, 0x74, 0x63, 0x68] => "switch",
        [0x74, 0x68, 0x69, 0x73] => "this",
        [0x74, 0x68, 0x72, 0x6F, 0x77] => "throw",
        [0x74, 0x72, 0x75, 0x65] => "true",
        [0x74, 0x72, 0x79] => "try",
        [0x74, 0x79, 0x70, 0x65, 0x6F, 0x66] => "typeof",
        [0x76, 0x61, 0x72] => "var",
        [0x76, 0x6F, 0x69, 0x64] => "void",
        [0x77, 0x68, 0x69, 0x6C, 0x65] => "while",
        [0x77, 0x69, 0x74, 0x68] => "with",
        [0x79, 0x69, 0x65, 0x6C, 0x64] => "yield",
        [0x6C, 0x65, 0x74] => "let",
        [0x73, 0x74, 0x61, 0x74, 0x69, 0x63] => "static",
        [0x61, 0x73, 0x79, 0x6E, 0x63] => "async",
        [0x6F, 0x66] => "of",
        [0x67, 0x65, 0x74] => "get",
        [0x73, 0x65, 0x74] => "set",
        [0x66, 0x72, 0x6F, 0x6D] => "from",
        [0x61, 0x73] => "as",
        [0x74, 0x61, 0x72, 0x67, 0x65, 0x74] => "target",
        [0x6D, 0x65, 0x74, 0x61] => "meta",
        [0x69, 0x6D, 0x70, 0x6C, 0x65, 0x6D, 0x65, 0x6E, 0x74, 0x73] => "implements",
        [0x69, 0x6E, 0x74, 0x65, 0x72, 0x66, 0x61, 0x63, 0x65] => "interface",
        [0x70, 0x61, 0x63, 0x6B, 0x61, 0x67, 0x65] => "package",
        [0x70, 0x72, 0x69, 0x76, 0x61, 0x74, 0x65] => "private",
        [0x70, 0x72, 0x6F, 0x74, 0x65, 0x63, 0x74, 0x65, 0x64] => "protected",
        [0x70, 0x75, 0x62, 0x6C, 0x69, 0x63] => "public",
        [0x65, 0x76, 0x61, 0x6C] => "eval",
        [0x61, 0x72, 0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x73] => "arguments",
        [
            0x63,
            0x6F,
            0x6E,
            0x73,
            0x74,
            0x72,
            0x75,
            0x63,
            0x74,
            0x6F,
            0x72,
        ] => "constructor",
        [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x74, 0x79, 0x70, 0x65] => "prototype",
        [0x5F, 0x5F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x5F, 0x5F] => "__proto__",
        _ => "",
    }
}

/// The punctuator of [`PUNCTS`] that `text` is, `""` if none: the entry of
/// [`PUNCTS`] with those code points, as one `match` (see [`word`]).
pub fn punct(text: &[u32]) -> &'static str {
    match text {
        [0x7B] => "{",
        [0x28] => "(",
        [0x29] => ")",
        [0x5B] => "[",
        [0x5D] => "]",
        [0x2E] => ".",
        [0x2E, 0x2E, 0x2E] => "...",
        [0x3B] => ";",
        [0x2C] => ",",
        [0x3C] => "<",
        [0x3E] => ">",
        [0x3C, 0x3D] => "<=",
        [0x3E, 0x3D] => ">=",
        [0x3D, 0x3D] => "==",
        [0x21, 0x3D] => "!=",
        [0x3D, 0x3D, 0x3D] => "===",
        [0x21, 0x3D, 0x3D] => "!==",
        [0x2B] => "+",
        [0x2D] => "-",
        [0x2A] => "*",
        [0x25] => "%",
        [0x2A, 0x2A] => "**",
        [0x2B, 0x2B] => "++",
        [0x2D, 0x2D] => "--",
        [0x3C, 0x3C] => "<<",
        [0x3E, 0x3E] => ">>",
        [0x3E, 0x3E, 0x3E] => ">>>",
        [0x26] => "&",
        [0x7C] => "|",
        [0x5E] => "^",
        [0x21] => "!",
        [0x7E] => "~",
        [0x26, 0x26] => "&&",
        [0x7C, 0x7C] => "||",
        [0x3F, 0x3F] => "??",
        [0x3F] => "?",
        [0x3F, 0x2E] => "?.",
        [0x3A] => ":",
        [0x3D] => "=",
        [0x2B, 0x3D] => "+=",
        [0x2D, 0x3D] => "-=",
        [0x2A, 0x3D] => "*=",
        [0x25, 0x3D] => "%=",
        [0x2A, 0x2A, 0x3D] => "**=",
        [0x3C, 0x3C, 0x3D] => "<<=",
        [0x3E, 0x3E, 0x3D] => ">>=",
        [0x3E, 0x3E, 0x3E, 0x3D] => ">>>=",
        [0x26, 0x3D] => "&=",
        [0x7C, 0x3D] => "|=",
        [0x5E, 0x3D] => "^=",
        [0x26, 0x26, 0x3D] => "&&=",
        [0x7C, 0x7C, 0x3D] => "||=",
        [0x3F, 0x3F, 0x3D] => "??=",
        [0x3D, 0x3E] => "=>",
        [0x2F] => "/",
        [0x2F, 0x3D] => "/=",
        [0x7D] => "}",
        _ => "",
    }
}

/// How the parser reads a token: [`lex`] in the shipped parser. The Kani
/// harnesses (`src/proofs.rs`) put in its place a function that returns any
/// token [`lex`] can return (the lexer's proven contract, `next_token_proven`
/// of `clazel-js-lexer`: `pos <= start < end <= src.len()`, or the end of the
/// input at `src.len()`, or an error), so that a harness over the grammar does
/// not run the lexer, which is proven on its own (tier 2).
pub type LexFn = fn(&[u32], usize, Goal, bool) -> Option<Tok>;

/// Lexes the token at `pos` with `goal`; `None` is a lexical error, and the
/// answer for a `pos` past the end of `src`, which the lexer's contract
/// excludes (`next_token` requires `pos <= src.len()`).
pub fn lex(src: &[u32], pos: usize, goal: Goal, html: bool) -> Option<Tok> {
    if pos > src.len() {
        return None;
    }
    let r = next_token(src, pos, goal, html).ok()?;
    tok_of(src, r)
}

/// The parser's token for the lexer's result `r` on `src` (`None` if the
/// token's span is not inside `src`, which the lexer's contract excludes).
pub fn tok_of(src: &[u32], r: Next) -> Option<Tok> {
    match r {
        Next::Eof { newline_before } => Some(Tok {
            kind: ElementKind::WhiteSpace,
            start: src.len(),
            end: src.len(),
            nl: newline_before,
            eof: true,
            s: "",
            name: Vec::new(),
            word: "",
            escaped: false,
            bigint: false,
            legacy: false,
            invalid_escape: false,
        }),
        Next::Token(t) => {
            let el = t.element;
            let text = src.get(el.start..el.end)?;
            let mut tok = Tok {
                kind: el.kind,
                start: el.start,
                end: el.end,
                nl: t.newline_before,
                eof: false,
                s: "",
                name: Vec::new(),
                word: "",
                escaped: false,
                bigint: false,
                legacy: false,
                invalid_escape: false,
            };
            match el.kind {
                ElementKind::Punctuator
                | ElementKind::DivPunctuator
                | ElementKind::RightBracePunctuator => tok.s = punct(text),
                ElementKind::IdentifierName => {
                    if let Value::Name {
                        code_points,
                        escaped,
                    } = el.value
                    {
                        tok.escaped = escaped;
                        if !escaped {
                            tok.s = word(text);
                        }
                        tok.word = word(&code_points);
                        tok.name = code_points;
                    }
                }
                ElementKind::PrivateIdentifier => {
                    if let Value::Name {
                        code_points,
                        escaped,
                    } = el.value
                    {
                        tok.escaped = escaped;
                        tok.word = word(&code_points);
                        tok.name = code_points;
                    }
                }
                ElementKind::NumericLiteral => {
                    if let Value::Numeric { bigint, legacy } = el.value {
                        tok.bigint = bigint;
                        tok.legacy = legacy;
                    }
                }
                ElementKind::Template(_) => {
                    if let Value::Template { cooked, .. } = el.value {
                        tok.invalid_escape = cooked.is_none();
                    }
                }
                ElementKind::StringLiteral => {
                    if let Value::String { units } = el.value {
                        tok.name = units.iter().map(|u| u32::from(*u)).collect();
                    }
                    tok.legacy = has_legacy_escape(text);
                }
                _ => {}
            }
            Some(tok)
        }
    }
}

/// The source text of a `StringLiteral` holds a `LegacyOctalEscapeSequence` or
/// a `NonOctalDecimalEscapeSequence` (§12.9.4.1): `\1` to `\9`, or `\0` followed
/// by a decimal digit.
pub(crate) fn has_legacy_escape(text: &[u32]) -> bool {
    let digit = |c: Option<&u32>| c.is_some_and(|c| (0x30..=0x39).contains(c));
    let mut i = 0usize;
    while let Some(c) = text.get(i) {
        if *c == 0x5C {
            let n = text.get(i.saturating_add(1));
            if n.is_some_and(|n| (0x31..=0x39).contains(n)) {
                return true;
            }
            if n == Some(&0x30) && digit(text.get(i.saturating_add(2))) {
                return true;
            }
            i = i.saturating_add(2);
        } else {
            i = i.saturating_add(1);
        }
    }
    false
}

/// The resolved name `n` is a `ReservedWord` other than `yield` and `await`.
pub fn name_is_reserved_always(n: &[u32]) -> bool {
    is_reserved_always(word(n))
}

/// The token as the arena check ([`crate::arena_d`]) reads it.
pub fn dtok_of(t: &Tok) -> crate::arena_d::DTok {
    use crate::spec::{TemplateKind as ST, TokKind as SK};
    let kind = match t.kind {
        ElementKind::IdentifierName => SK::IdentifierName,
        ElementKind::PrivateIdentifier => SK::PrivateIdentifier,
        ElementKind::NumericLiteral => SK::NumericLiteral,
        ElementKind::StringLiteral => SK::StringLiteral,
        ElementKind::RegularExpressionLiteral => SK::RegularExpressionLiteral,
        ElementKind::Template(TemplateKind::NoSubstitution) => SK::Template(ST::NoSubstitution),
        ElementKind::Template(TemplateKind::Head) => SK::Template(ST::Head),
        ElementKind::Template(TemplateKind::Middle) => SK::Template(ST::Middle),
        ElementKind::Template(TemplateKind::Tail) => SK::Template(ST::Tail),
        _ => SK::Punctuator,
    };
    crate::arena_d::DTok {
        kind,
        start: t.start,
        end: t.end,
        nl: t.nl,
        escaped: t.escaped,
        legacy: t.legacy,
        invalid_escape: t.invalid_escape,
        name: t.name.clone(),
    }
}

impl Tok {
    /// The token is the punctuator `p`.
    pub fn is_p(&self, p: &str) -> bool {
        !self.eof && self.s == p && !matches!(self.kind, ElementKind::IdentifierName)
    }
    /// The token is the word `w` written without escapes.
    pub fn is_w(&self, w: &str) -> bool {
        !self.eof && self.s == w && matches!(self.kind, ElementKind::IdentifierName)
    }
    /// The token is an `IdentifierName`.
    pub fn is_name(&self) -> bool {
        !self.eof && matches!(self.kind, ElementKind::IdentifierName)
    }
    /// The token is a template component of kind `k`.
    pub fn is_tpl(&self, k: TemplateKind) -> bool {
        !self.eof && self.kind == ElementKind::Template(k)
    }
}

/// The words that cannot be an `Identifier` (§12.7.2), whatever the context:
/// `ReservedWord` except `yield` and `await`.
pub fn is_reserved_always(w: &str) -> bool {
    matches!(
        w,
        "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "import"
            | "in"
            | "instanceof"
            | "new"
            | "null"
            | "return"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
    )
}

/// The resolved name `n` is the word `w`.
pub fn name_is(n: &[u32], w: &str) -> bool {
    w.len() == n.len() && w.chars().zip(n.iter()).all(|(c, t)| u32::from(c) == *t)
}

/// The resolved name `n` is a `ReservedWord`, `yield` and `await` included.
pub fn name_is_reserved(n: &[u32]) -> bool {
    let w = word(n);
    is_reserved_always(w) || w == "yield" || w == "await"
}

/// The resolved name `n` is a word that is reserved in strict mode code
/// (§13.1.1 and §12.7.2's list): `implements`, `interface`, `let`, `package`,
/// `private`, `protected`, `public`, `static`, `yield`.
pub fn name_is_strict_reserved(n: &[u32]) -> bool {
    matches!(
        word(n),
        "implements"
            | "interface"
            | "let"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "static"
            | "yield"
    )
}
