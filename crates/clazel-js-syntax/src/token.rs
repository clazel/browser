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
    pub s: Sym,
    /// For an `IdentifierName` or `PrivateIdentifier`, its code points with
    /// the escapes resolved.
    pub name: Vec<u32>,
    /// [`word`] of [`Self::name`]: the word of [`WORDS`] the resolved name
    /// is, escaped or not, `""` if none. The parser reads the name only
    /// through this (whether it is reserved, `yield` or `await`).
    pub word: Sym,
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

/// A word of [`WORDS`] or a punctuator of [`PUNCTS`], or neither
/// ([`Sym::NONE`]): what the parser compares a token's text with. A number,
/// so that a comparison is one comparison of integers, with no loop over
/// the text (which a Kani harness would have to unwind for the longest word).
/// Written in the parser as [`sym!`]`("...")`, which is checked when the
/// crate is compiled: text that is no entry does not compile.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sym(pub(crate) u8);

impl Sym {
    /// Neither a word nor a punctuator.
    pub const NONE: Sym = Sym(0);

    /// The text: `""` for [`Sym::NONE`].
    pub fn text(self) -> &'static str {
        let i = usize::from(self.0);
        match i.checked_sub(1) {
            None => "",
            Some(k) if k < WORDS.len() => WORDS.get(k).copied().unwrap_or(""),
            Some(k) => PUNCTS
                .get(k.saturating_sub(WORDS.len()))
                .copied()
                .unwrap_or(""),
        }
    }
}

/// The [`token::Sym`](crate::token::Sym) of a word of
/// [`WORDS`](crate::token::WORDS) or a punctuator of
/// [`PUNCTS`](crate::token::PUNCTS), written as its text: `sym!("(")`.
/// Usable as a pattern.
#[macro_export]
macro_rules! sym {
    ("await") => {
        $crate::token::Sym(1)
    };
    ("break") => {
        $crate::token::Sym(2)
    };
    ("case") => {
        $crate::token::Sym(3)
    };
    ("catch") => {
        $crate::token::Sym(4)
    };
    ("class") => {
        $crate::token::Sym(5)
    };
    ("const") => {
        $crate::token::Sym(6)
    };
    ("continue") => {
        $crate::token::Sym(7)
    };
    ("debugger") => {
        $crate::token::Sym(8)
    };
    ("default") => {
        $crate::token::Sym(9)
    };
    ("delete") => {
        $crate::token::Sym(10)
    };
    ("do") => {
        $crate::token::Sym(11)
    };
    ("else") => {
        $crate::token::Sym(12)
    };
    ("enum") => {
        $crate::token::Sym(13)
    };
    ("export") => {
        $crate::token::Sym(14)
    };
    ("extends") => {
        $crate::token::Sym(15)
    };
    ("false") => {
        $crate::token::Sym(16)
    };
    ("finally") => {
        $crate::token::Sym(17)
    };
    ("for") => {
        $crate::token::Sym(18)
    };
    ("function") => {
        $crate::token::Sym(19)
    };
    ("if") => {
        $crate::token::Sym(20)
    };
    ("import") => {
        $crate::token::Sym(21)
    };
    ("in") => {
        $crate::token::Sym(22)
    };
    ("instanceof") => {
        $crate::token::Sym(23)
    };
    ("new") => {
        $crate::token::Sym(24)
    };
    ("null") => {
        $crate::token::Sym(25)
    };
    ("return") => {
        $crate::token::Sym(26)
    };
    ("super") => {
        $crate::token::Sym(27)
    };
    ("switch") => {
        $crate::token::Sym(28)
    };
    ("this") => {
        $crate::token::Sym(29)
    };
    ("throw") => {
        $crate::token::Sym(30)
    };
    ("true") => {
        $crate::token::Sym(31)
    };
    ("try") => {
        $crate::token::Sym(32)
    };
    ("typeof") => {
        $crate::token::Sym(33)
    };
    ("var") => {
        $crate::token::Sym(34)
    };
    ("void") => {
        $crate::token::Sym(35)
    };
    ("while") => {
        $crate::token::Sym(36)
    };
    ("with") => {
        $crate::token::Sym(37)
    };
    ("yield") => {
        $crate::token::Sym(38)
    };
    ("let") => {
        $crate::token::Sym(39)
    };
    ("static") => {
        $crate::token::Sym(40)
    };
    ("async") => {
        $crate::token::Sym(41)
    };
    ("of") => {
        $crate::token::Sym(42)
    };
    ("get") => {
        $crate::token::Sym(43)
    };
    ("set") => {
        $crate::token::Sym(44)
    };
    ("from") => {
        $crate::token::Sym(45)
    };
    ("as") => {
        $crate::token::Sym(46)
    };
    ("target") => {
        $crate::token::Sym(47)
    };
    ("meta") => {
        $crate::token::Sym(48)
    };
    ("implements") => {
        $crate::token::Sym(49)
    };
    ("interface") => {
        $crate::token::Sym(50)
    };
    ("package") => {
        $crate::token::Sym(51)
    };
    ("private") => {
        $crate::token::Sym(52)
    };
    ("protected") => {
        $crate::token::Sym(53)
    };
    ("public") => {
        $crate::token::Sym(54)
    };
    ("eval") => {
        $crate::token::Sym(55)
    };
    ("arguments") => {
        $crate::token::Sym(56)
    };
    ("constructor") => {
        $crate::token::Sym(57)
    };
    ("prototype") => {
        $crate::token::Sym(58)
    };
    ("__proto__") => {
        $crate::token::Sym(59)
    };
    ("{") => {
        $crate::token::Sym(60)
    };
    ("(") => {
        $crate::token::Sym(61)
    };
    (")") => {
        $crate::token::Sym(62)
    };
    ("[") => {
        $crate::token::Sym(63)
    };
    ("]") => {
        $crate::token::Sym(64)
    };
    (".") => {
        $crate::token::Sym(65)
    };
    ("...") => {
        $crate::token::Sym(66)
    };
    (";") => {
        $crate::token::Sym(67)
    };
    (",") => {
        $crate::token::Sym(68)
    };
    ("<") => {
        $crate::token::Sym(69)
    };
    (">") => {
        $crate::token::Sym(70)
    };
    ("<=") => {
        $crate::token::Sym(71)
    };
    (">=") => {
        $crate::token::Sym(72)
    };
    ("==") => {
        $crate::token::Sym(73)
    };
    ("!=") => {
        $crate::token::Sym(74)
    };
    ("===") => {
        $crate::token::Sym(75)
    };
    ("!==") => {
        $crate::token::Sym(76)
    };
    ("+") => {
        $crate::token::Sym(77)
    };
    ("-") => {
        $crate::token::Sym(78)
    };
    ("*") => {
        $crate::token::Sym(79)
    };
    ("%") => {
        $crate::token::Sym(80)
    };
    ("**") => {
        $crate::token::Sym(81)
    };
    ("++") => {
        $crate::token::Sym(82)
    };
    ("--") => {
        $crate::token::Sym(83)
    };
    ("<<") => {
        $crate::token::Sym(84)
    };
    (">>") => {
        $crate::token::Sym(85)
    };
    (">>>") => {
        $crate::token::Sym(86)
    };
    ("&") => {
        $crate::token::Sym(87)
    };
    ("|") => {
        $crate::token::Sym(88)
    };
    ("^") => {
        $crate::token::Sym(89)
    };
    ("!") => {
        $crate::token::Sym(90)
    };
    ("~") => {
        $crate::token::Sym(91)
    };
    ("&&") => {
        $crate::token::Sym(92)
    };
    ("||") => {
        $crate::token::Sym(93)
    };
    ("??") => {
        $crate::token::Sym(94)
    };
    ("?") => {
        $crate::token::Sym(95)
    };
    ("?.") => {
        $crate::token::Sym(96)
    };
    (":") => {
        $crate::token::Sym(97)
    };
    ("=") => {
        $crate::token::Sym(98)
    };
    ("+=") => {
        $crate::token::Sym(99)
    };
    ("-=") => {
        $crate::token::Sym(100)
    };
    ("*=") => {
        $crate::token::Sym(101)
    };
    ("%=") => {
        $crate::token::Sym(102)
    };
    ("**=") => {
        $crate::token::Sym(103)
    };
    ("<<=") => {
        $crate::token::Sym(104)
    };
    (">>=") => {
        $crate::token::Sym(105)
    };
    (">>>=") => {
        $crate::token::Sym(106)
    };
    ("&=") => {
        $crate::token::Sym(107)
    };
    ("|=") => {
        $crate::token::Sym(108)
    };
    ("^=") => {
        $crate::token::Sym(109)
    };
    ("&&=") => {
        $crate::token::Sym(110)
    };
    ("||=") => {
        $crate::token::Sym(111)
    };
    ("??=") => {
        $crate::token::Sym(112)
    };
    ("=>") => {
        $crate::token::Sym(113)
    };
    ("/") => {
        $crate::token::Sym(114)
    };
    ("/=") => {
        $crate::token::Sym(115)
    };
    ("}") => {
        $crate::token::Sym(116)
    };
}

/// The entry of [`WORDS`] whose code points `text` is, [`Sym::NONE`] if
/// none (`tests/parser.rs` checks every entry), written as one `match`, with
/// no loop for a Kani harness to unwind once per word.
pub fn word(text: &[u32]) -> Sym {
    match text {
        [0x61, 0x77, 0x61, 0x69, 0x74] => sym!("await"),
        [0x62, 0x72, 0x65, 0x61, 0x6B] => sym!("break"),
        [0x63, 0x61, 0x73, 0x65] => sym!("case"),
        [0x63, 0x61, 0x74, 0x63, 0x68] => sym!("catch"),
        [0x63, 0x6C, 0x61, 0x73, 0x73] => sym!("class"),
        [0x63, 0x6F, 0x6E, 0x73, 0x74] => sym!("const"),
        [0x63, 0x6F, 0x6E, 0x74, 0x69, 0x6E, 0x75, 0x65] => sym!("continue"),
        [0x64, 0x65, 0x62, 0x75, 0x67, 0x67, 0x65, 0x72] => sym!("debugger"),
        [0x64, 0x65, 0x66, 0x61, 0x75, 0x6C, 0x74] => sym!("default"),
        [0x64, 0x65, 0x6C, 0x65, 0x74, 0x65] => sym!("delete"),
        [0x64, 0x6F] => sym!("do"),
        [0x65, 0x6C, 0x73, 0x65] => sym!("else"),
        [0x65, 0x6E, 0x75, 0x6D] => sym!("enum"),
        [0x65, 0x78, 0x70, 0x6F, 0x72, 0x74] => sym!("export"),
        [0x65, 0x78, 0x74, 0x65, 0x6E, 0x64, 0x73] => sym!("extends"),
        [0x66, 0x61, 0x6C, 0x73, 0x65] => sym!("false"),
        [0x66, 0x69, 0x6E, 0x61, 0x6C, 0x6C, 0x79] => sym!("finally"),
        [0x66, 0x6F, 0x72] => sym!("for"),
        [0x66, 0x75, 0x6E, 0x63, 0x74, 0x69, 0x6F, 0x6E] => sym!("function"),
        [0x69, 0x66] => sym!("if"),
        [0x69, 0x6D, 0x70, 0x6F, 0x72, 0x74] => sym!("import"),
        [0x69, 0x6E] => sym!("in"),
        [0x69, 0x6E, 0x73, 0x74, 0x61, 0x6E, 0x63, 0x65, 0x6F, 0x66] => sym!("instanceof"),
        [0x6E, 0x65, 0x77] => sym!("new"),
        [0x6E, 0x75, 0x6C, 0x6C] => sym!("null"),
        [0x72, 0x65, 0x74, 0x75, 0x72, 0x6E] => sym!("return"),
        [0x73, 0x75, 0x70, 0x65, 0x72] => sym!("super"),
        [0x73, 0x77, 0x69, 0x74, 0x63, 0x68] => sym!("switch"),
        [0x74, 0x68, 0x69, 0x73] => sym!("this"),
        [0x74, 0x68, 0x72, 0x6F, 0x77] => sym!("throw"),
        [0x74, 0x72, 0x75, 0x65] => sym!("true"),
        [0x74, 0x72, 0x79] => sym!("try"),
        [0x74, 0x79, 0x70, 0x65, 0x6F, 0x66] => sym!("typeof"),
        [0x76, 0x61, 0x72] => sym!("var"),
        [0x76, 0x6F, 0x69, 0x64] => sym!("void"),
        [0x77, 0x68, 0x69, 0x6C, 0x65] => sym!("while"),
        [0x77, 0x69, 0x74, 0x68] => sym!("with"),
        [0x79, 0x69, 0x65, 0x6C, 0x64] => sym!("yield"),
        [0x6C, 0x65, 0x74] => sym!("let"),
        [0x73, 0x74, 0x61, 0x74, 0x69, 0x63] => sym!("static"),
        [0x61, 0x73, 0x79, 0x6E, 0x63] => sym!("async"),
        [0x6F, 0x66] => sym!("of"),
        [0x67, 0x65, 0x74] => sym!("get"),
        [0x73, 0x65, 0x74] => sym!("set"),
        [0x66, 0x72, 0x6F, 0x6D] => sym!("from"),
        [0x61, 0x73] => sym!("as"),
        [0x74, 0x61, 0x72, 0x67, 0x65, 0x74] => sym!("target"),
        [0x6D, 0x65, 0x74, 0x61] => sym!("meta"),
        [0x69, 0x6D, 0x70, 0x6C, 0x65, 0x6D, 0x65, 0x6E, 0x74, 0x73] => sym!("implements"),
        [0x69, 0x6E, 0x74, 0x65, 0x72, 0x66, 0x61, 0x63, 0x65] => sym!("interface"),
        [0x70, 0x61, 0x63, 0x6B, 0x61, 0x67, 0x65] => sym!("package"),
        [0x70, 0x72, 0x69, 0x76, 0x61, 0x74, 0x65] => sym!("private"),
        [0x70, 0x72, 0x6F, 0x74, 0x65, 0x63, 0x74, 0x65, 0x64] => sym!("protected"),
        [0x70, 0x75, 0x62, 0x6C, 0x69, 0x63] => sym!("public"),
        [0x65, 0x76, 0x61, 0x6C] => sym!("eval"),
        [0x61, 0x72, 0x67, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x73] => sym!("arguments"),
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
        ] => sym!("constructor"),
        [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x74, 0x79, 0x70, 0x65] => sym!("prototype"),
        [0x5F, 0x5F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x5F, 0x5F] => sym!("__proto__"),
        _ => Sym::NONE,
    }
}

/// The entry of [`PUNCTS`] whose code points `text` is, [`Sym::NONE`] if
/// none, as one `match` (see [`word`]).
pub fn punct(text: &[u32]) -> Sym {
    match text {
        [0x7B] => sym!("{"),
        [0x28] => sym!("("),
        [0x29] => sym!(")"),
        [0x5B] => sym!("["),
        [0x5D] => sym!("]"),
        [0x2E] => sym!("."),
        [0x2E, 0x2E, 0x2E] => sym!("..."),
        [0x3B] => sym!(";"),
        [0x2C] => sym!(","),
        [0x3C] => sym!("<"),
        [0x3E] => sym!(">"),
        [0x3C, 0x3D] => sym!("<="),
        [0x3E, 0x3D] => sym!(">="),
        [0x3D, 0x3D] => sym!("=="),
        [0x21, 0x3D] => sym!("!="),
        [0x3D, 0x3D, 0x3D] => sym!("==="),
        [0x21, 0x3D, 0x3D] => sym!("!=="),
        [0x2B] => sym!("+"),
        [0x2D] => sym!("-"),
        [0x2A] => sym!("*"),
        [0x25] => sym!("%"),
        [0x2A, 0x2A] => sym!("**"),
        [0x2B, 0x2B] => sym!("++"),
        [0x2D, 0x2D] => sym!("--"),
        [0x3C, 0x3C] => sym!("<<"),
        [0x3E, 0x3E] => sym!(">>"),
        [0x3E, 0x3E, 0x3E] => sym!(">>>"),
        [0x26] => sym!("&"),
        [0x7C] => sym!("|"),
        [0x5E] => sym!("^"),
        [0x21] => sym!("!"),
        [0x7E] => sym!("~"),
        [0x26, 0x26] => sym!("&&"),
        [0x7C, 0x7C] => sym!("||"),
        [0x3F, 0x3F] => sym!("??"),
        [0x3F] => sym!("?"),
        [0x3F, 0x2E] => sym!("?."),
        [0x3A] => sym!(":"),
        [0x3D] => sym!("="),
        [0x2B, 0x3D] => sym!("+="),
        [0x2D, 0x3D] => sym!("-="),
        [0x2A, 0x3D] => sym!("*="),
        [0x25, 0x3D] => sym!("%="),
        [0x2A, 0x2A, 0x3D] => sym!("**="),
        [0x3C, 0x3C, 0x3D] => sym!("<<="),
        [0x3E, 0x3E, 0x3D] => sym!(">>="),
        [0x3E, 0x3E, 0x3E, 0x3D] => sym!(">>>="),
        [0x26, 0x3D] => sym!("&="),
        [0x7C, 0x3D] => sym!("|="),
        [0x5E, 0x3D] => sym!("^="),
        [0x26, 0x26, 0x3D] => sym!("&&="),
        [0x7C, 0x7C, 0x3D] => sym!("||="),
        [0x3F, 0x3F, 0x3D] => sym!("??="),
        [0x3D, 0x3E] => sym!("=>"),
        [0x2F] => sym!("/"),
        [0x2F, 0x3D] => sym!("/="),
        [0x7D] => sym!("}"),
        _ => Sym::NONE,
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
            s: Sym::NONE,
            name: Vec::new(),
            word: Sym::NONE,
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
                s: Sym::NONE,
                name: Vec::new(),
                word: Sym::NONE,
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
    pub fn is_p(&self, p: Sym) -> bool {
        !self.eof && self.s == p && !matches!(self.kind, ElementKind::IdentifierName)
    }
    /// The token is the word `w` written without escapes.
    pub fn is_w(&self, w: Sym) -> bool {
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
pub fn is_reserved_always(w: Sym) -> bool {
    matches!(
        w,
        sym!("break")
            | sym!("case")
            | sym!("catch")
            | sym!("class")
            | sym!("const")
            | sym!("continue")
            | sym!("debugger")
            | sym!("default")
            | sym!("delete")
            | sym!("do")
            | sym!("else")
            | sym!("enum")
            | sym!("export")
            | sym!("extends")
            | sym!("false")
            | sym!("finally")
            | sym!("for")
            | sym!("function")
            | sym!("if")
            | sym!("import")
            | sym!("in")
            | sym!("instanceof")
            | sym!("new")
            | sym!("null")
            | sym!("return")
            | sym!("super")
            | sym!("switch")
            | sym!("this")
            | sym!("throw")
            | sym!("true")
            | sym!("try")
            | sym!("typeof")
            | sym!("var")
            | sym!("void")
            | sym!("while")
            | sym!("with")
    )
}

/// The resolved name `n` is the word `w`.
pub fn name_is(n: &[u32], w: &str) -> bool {
    w.len() == n.len() && w.chars().zip(n.iter()).all(|(c, t)| u32::from(c) == *t)
}

/// The resolved name `n` is a `ReservedWord`, `yield` and `await` included.
pub fn name_is_reserved(n: &[u32]) -> bool {
    let w = word(n);
    is_reserved_always(w) || w == sym!("yield") || w == sym!("await")
}

/// The resolved name `n` is a word that is reserved in strict mode code
/// (§13.1.1 and §12.7.2's list): `implements`, `interface`, `let`, `package`,
/// `private`, `protected`, `public`, `static`, `yield`.
pub fn name_is_strict_reserved(n: &[u32]) -> bool {
    matches!(
        word(n),
        sym!("implements")
            | sym!("interface")
            | sym!("let")
            | sym!("package")
            | sym!("private")
            | sym!("protected")
            | sym!("public")
            | sym!("static")
            | sym!("yield")
    )
}
