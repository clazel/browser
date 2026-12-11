//! Kani harnesses for `clazel-js-syntax`: every harness runs one piece of
//! the parser on every input within its bound, and checks for panics,
//! arithmetic overflow, reads outside a slice and loops that pass their
//! bound. The crate is not yet tier 1: the productions themselves have no
//! harness that finishes (see below).
//!
//! The parser is checked piece by piece, as whole parses do not finish under
//! CBMC (measured: `exec::parse` on one symbolic code point):
//!
//! - **The lexer** is not run: [`any_tok`] stands in for it (the parser reads
//!   tokens through [`crate::token::LexFn`]) and returns any token the
//!   lexer's proven contract allows. `clazel-js-lexer` is tier 2.
//! - **The cursor** ([`cursor_any_3`]) and **the depth guard**
//!   ([`nest_any_depth`]) are checked on their own.
//! - **The productions** are not yet checked. [`Parser::enter`] and
//!   [`crate::parser::DeepFn`] are the seams meant to check one production
//!   at a time, with every production it calls answering any result; but
//!   CBMC still explores the callees' bodies under that runtime seam
//!   (measured: `parse_binary` on three code points did not finish in 19
//!   hours, and `parse_exp` on one did not finish in 10 minutes).
//! - **Dropping** the parser at the end of a harness is left out
//!   (`std::mem::forget`): it is `Vec`'s drop, which cannot panic, and it costs
//!   CBMC more than the parse (measured: 48 million clauses against 0.7
//!   million for one `bump`).

use crate::ast::{Node, NodeKind, Op};
use crate::check::finish;
use crate::exec::{compact, is_root_kind};
use crate::parser::Cx;
use crate::token::*;
use clazel_js_lexer::spec::{ElementKind, TemplateKind};

fn node(kind: NodeKind, start: usize, end: usize, children: Vec<u32>) -> Node {
    Node {
        kind,
        op: Op::None,
        flag: false,
        start,
        end,
        children,
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn name_is_total() {
    let a: [u32; 3] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 3);
    let _ = name_is(&a[..n], "await");
}

#[kani::proof]
fn tok_predicates_total() {
    let kinds = [
        ElementKind::IdentifierName,
        ElementKind::Punctuator,
        ElementKind::Template(TemplateKind::Head),
    ];
    let i: usize = kani::any();
    kani::assume(i < 3);
    let t = Tok {
        kind: kinds[i],
        start: kani::any(),
        end: kani::any(),
        nl: kani::any(),
        eof: kani::any(),
        s: crate::sym!("("),
        name: Vec::new(),
        word: Sym::NONE,
        escaped: kani::any(),
        bigint: kani::any(),
        legacy: kani::any(),
        invalid_escape: kani::any(),
    };
    let _ = (
        t.is_p(crate::sym!("(")),
        t.is_w(crate::sym!("(")),
        t.is_name(),
    );
    let _ = t.is_tpl(TemplateKind::Head);
    let _ = dtok_of(&t);
}

#[kani::proof]
#[kani::unwind(4)]
fn compact_one_node() {
    let c: u32 = kani::any();
    let root: u32 = kani::any();
    kani::assume(root < 2);
    let nodes = vec![node(NodeKind::Absent, 0, 0, vec![c])];
    let out = compact(nodes, root);
    assert!(out.len() <= 1);
}

#[kani::proof]
#[kani::unwind(5)]
fn finish_two_nodes() {
    let c: u32 = kani::any();
    let len: usize = kani::any();
    let (s0, e0, s1, e1): (usize, usize, usize, usize) =
        (kani::any(), kani::any(), kani::any(), kani::any());
    let root_first: bool = kani::any();
    let k0 = if root_first {
        NodeKind::Script
    } else {
        NodeKind::Absent
    };
    let nodes = vec![
        node(k0, s0, e0, Vec::new()),
        node(NodeKind::Script, s1, e1, vec![c]),
    ];
    let _ = finish(nodes, len);
}

#[kani::proof]
fn is_root_kind_total() {
    let _ = is_root_kind(NodeKind::Script);
}

#[kani::proof]
fn parser_cx() {
    let cx = Cx {
        y: kani::any(),
        a: kani::any(),
        i: kani::any(),
        r: kani::any(),
    };
    let _ = cx.with_in(kani::any());
}

#[kani::proof]
#[kani::unwind(6)]
fn has_legacy_escape_total() {
    let a: [u32; 4] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 4);
    let _ = has_legacy_escape(&a[..n]);
}

// ----- the parser, with the lexer replaced by its contract --------------

use crate::parser::{NEST_LIMIT, Parser, R};
use clazel_js_lexer::spec::Goal;

/// Any [`Sym`] of an entry of `WORDS` (`words`) or of `PUNCTS`, or
/// [`Sym::NONE`].
fn any_sym(words: bool) -> Sym {
    let i: u8 = kani::any();
    let (first, n) = if words {
        (1, WORDS.len())
    } else {
        (1 + WORDS.len(), PUNCTS.len())
    };
    if i == 0 {
        return Sym::NONE;
    }
    kani::assume(usize::from(i) >= first && usize::from(i) < first + n);
    Sym(i)
}

/// Any token [`crate::token::lex`] can return at `pos` of `src`: an error; the
/// end of the input, at `src.len()`; or a token with `pos <= start < end <=
/// src.len()` (`next_token_proven` of `clazel-js-lexer`, which Verus proves of
/// the lexer), of any kind, with any text the parser interns for its kind and
/// any answer to what the parser asks of its name. More than the lexer can
/// return (the kind, text and name need not agree with `src`, and two reads
/// of one position need not agree), so a harness that passes with it passes
/// with the lexer, with two exceptions, both stated in the crate's README:
/// each token is one code point, at `pos` (spans reach the parser's control
/// flow in one place, below), and the name itself is empty (the parser reads
/// it only through `Tok::word`, which is any of the answers).
fn any_tok(src: &[u32], pos: usize, _goal: Goal, _html: bool) -> Option<Tok> {
    let len = src.len();
    if pos > len || kani::any() {
        return None;
    }
    let mut t = Tok {
        kind: ElementKind::WhiteSpace,
        start: len,
        end: len,
        nl: kani::any(),
        eof: true,
        s: Sym::NONE,
        name: Vec::new(),
        word: Sym::NONE,
        escaped: false,
        bigint: false,
        legacy: false,
        invalid_escape: false,
    };
    if pos == len || kani::any() {
        return Some(t);
    }
    let (start, end): (usize, usize) = (kani::any(), kani::any());
    kani::assume(pos <= start && start < end && end <= len);
    t.start = start;
    t.end = end;
    t.eof = false;
    t.kind = match kani::any::<u8>() {
        0 => ElementKind::IdentifierName,
        1 => ElementKind::PrivateIdentifier,
        2 => ElementKind::Punctuator,
        3 => ElementKind::NumericLiteral,
        4 => ElementKind::StringLiteral,
        5 => ElementKind::Template(TemplateKind::NoSubstitution),
        6 => ElementKind::Template(TemplateKind::Head),
        7 => ElementKind::Template(TemplateKind::Middle),
        8 => ElementKind::Template(TemplateKind::Tail),
        9 => ElementKind::DivPunctuator,
        10 => ElementKind::RightBracePunctuator,
        _ => ElementKind::RegularExpressionLiteral,
    };
    t.s = match t.kind {
        ElementKind::Punctuator
        | ElementKind::DivPunctuator
        | ElementKind::RightBracePunctuator => any_sym(false),
        ElementKind::IdentifierName => any_sym(true),
        _ => Sym::NONE,
    };
    // The parser reads the name only through `word` (`Tok::word`): whether it
    // is `yield`, `await` or another reserved word. These four words give
    // every answer any name can.
    if matches!(
        t.kind,
        ElementKind::IdentifierName | ElementKind::PrivateIdentifier
    ) {
        t.word = match kani::any::<u8>() {
            0 => crate::sym!("yield"),
            1 => crate::sym!("await"),
            2 => crate::sym!("break"),
            _ => Sym::NONE,
        };
    }
    t.escaped = kani::any();
    t.bigint = kani::any();
    t.legacy = kani::any();
    t.invalid_escape = kani::any();
    Some(t)
}

/// A parser over `src` reading [`any_tok`], with room for `room` more calls of
/// [`Parser::nest`] before [`crate::api::ParseError::TooDeep`].
fn parser_at(src: &[u32], room: usize) -> Option<Parser<'_>> {
    let mut p = Parser::with_lexer(src, kani::any(), any_tok).ok()?;
    p.depth = NEST_LIMIT.saturating_sub(room);
    Some(p)
}

/// What every parsing function keeps, whatever it returns: the current token
/// and the end of the previous one inside the source text, one level and one
/// mark per node, the depth where it was.
fn kept(p: &Parser<'_>, len: usize, depth: usize) {
    assert!(p.t.start <= p.t.end && p.t.end <= len);
    assert!(p.prev_end <= len);
    assert!(p.lv.len() == p.nodes.len());
    assert!(p.marks.len() == p.nodes.len());
    assert!(p.depth == depth);
}

/// A result of a parsing function is a node of the arena.
fn in_arena(p: &Parser<'_>, r: &R<u32>) {
    if let Ok(id) = r {
        assert!((*id as usize) < p.nodes.len());
    }
}

fn any_cx() -> Cx {
    Cx {
        y: kani::any(),
        a: kani::any(),
        i: kani::any(),
        r: kani::any(),
    }
}

/// The token cursor: any three of its operations, in any order, on any
/// tokens of a source text of three code points.
#[kani::proof]
#[kani::unwind(4)]
#[kani::solver(cadical)]
fn cursor_any_3() {
    let src: [u32; 3] = kani::any();
    let Some(mut p) = parser_at(&src, 0) else {
        return;
    };
    let d = p.depth;
    for _ in 0..3 {
        let _ = match kani::any::<u8>() {
            0 => p.bump(),
            1 => p.peek().map(|_| ()),
            2 => p.relex_regexp(),
            3 => p.relex_template_tail(),
            4 => p.eat_p(crate::sym!(",")).map(|_| ()),
            5 => p.expect_p(crate::sym!(")")),
            6 => p.expect_w(crate::sym!("while")),
            _ => p.semi().map(|_| ()),
        };
        kept(&p, src.len(), d);
    }
    assert!(p.rec.len() <= 3);
    std::mem::forget(p);
}

/// The depth guard: from any depth, [`Parser::nest`] runs the production one
/// level deeper and restores the depth, or past [`NEST_LIMIT`] answers
/// [`crate::api::ParseError::TooDeep`] without running it; the depth never
/// overflows.
#[kani::proof]
#[kani::unwind(4)]
#[kani::solver(cadical)]
fn nest_any_depth() {
    let src: [u32; 0] = [];
    let Some(mut p) = parser_at(&src, 0) else {
        return;
    };
    let d: usize = kani::any();
    p.depth = d;
    let answer: u32 = kani::any();
    let r = p.nest(|q| {
        assert!(q.depth == d + 1 && d < NEST_LIMIT);
        Ok(answer)
    });
    assert!(p.depth == d);
    if d >= NEST_LIMIT {
        assert!(r == Err(crate::api::ParseError::TooDeep));
    } else {
        assert!(r == Ok(answer));
    }
    std::mem::forget(p);
}
