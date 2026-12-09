//! Kani harnesses (Tier 1). Compiled only under `cargo kani`.
//!
//! Each harness runs one step of the parser on **every** input within the
//! bound in its name: a symbolic array of code units, a symbolic length, and
//! a symbolic start position, in the mode in its name. Kani checks that no
//! panic, arithmetic overflow or read outside a slice is reachable, and its
//! unwinding assertions check that every loop and recursion finishes within
//! the stated bound. The bounds are also in the crate's README.
//!
//! The harnesses are cut along the grammar's structure, because the whole parser
//! is beyond CBMC (see "Not done"):
//!
//! - **The cursor** ([`Parser::peek_with`], [`Parser::bump_cp`], [`Parser::adv`],
//!   [`Parser::unit`]): any position of any pattern of up to 4 units, in each mode.
//! - **Numbers** ([`Parser::digits_at`], [`Parser::scan_braces`],
//!   [`Parser::digits_greater`], [`Parser::quantifier`]): up to 6 units.
//! - **Escapes** ([`Parser::character_escape`], [`Parser::unicode_escape_body`],
//!   [`Parser::legacy_octal`], [`Parser::decimal_escape`],
//!   [`Parser::property_escape`]), each in the modes it reads differently, up to
//!   3 to 8 units (in each harness's name).
//! - **Modifiers and group names** ([`Parser::modifiers`], [`Parser::group_name`]).
//! - **Flags** ([`Flags::parse`]): any string of up to 9 units.
//!
//! Each step is checked for what its callers rely on: the position stays inside
//! the pattern, and a step that returns `Ok` consumed something (the loops that
//! call it terminate because of that), and an error's position is inside the
//! pattern.
//!
//! Every tree a harness gets back is passed to `core::mem::forget`: the drop glue
//! of the syntax tree is recursive, and CBMC unrolls it (a harness that dropped
//! an `Atom` ran over six CPU-minutes; with `forget`, six seconds).
//!
//! - **The tree-building loops' steps** ([`Parser::term_leaf`], [`Parser::atom_escape`],
//!   [`Parser::group_head`], [`Parser::class_atom`], [`Parser::class_range`],
//!   [`Parser::class_set_operand_leaf`], [`Parser::class_set_range`]) and the
//!   depth bound ([`Parser::enter`]).
//!
//! # How the whole parse is covered
//!
//! The whole parse ([`super::parse`]) is beyond CBMC: on a symbolic pattern
//! of one to three units, with the tree's `Vec`s growing and its recursive
//! drop glue on the error paths, it did not finish in 5 to 14 CPU-minutes
//! (also tried with `kissat` and `forget`, 13 minutes, stopped). So it is cut
//! into steps, and the parser is their composition:
//!
//! - every loop that builds a node list (`disjunction`, `alternative`,
//!   `class_ranges`, `class_set_expr_body`, `class_string_disjunction`,
//!   `group_name`) pushes what one harnessed step returns, and the step
//!   either consumes at least one code unit, stops at a delimiter without
//!   consuming, or fails; so each loop runs at most once per code unit;
//! - the recursion (a group's body, a lookaround's, a nested class's) goes
//!   through [`Parser::enter`], which refuses a depth past
//!   [`super::MAX_DEPTH`]; the harnesses exclude `(` and `[` from the pattern
//!   where a step would recurse, and the part before the recursion has its
//!   own harness;
//! - the code that joins the steps uses `get` for every access and checked or
//!   saturating arithmetic, which the workspace lints enforce.
//!
//! That the joins are right is the argument above, not a Kani result; the
//! tests run them (`tests/parser.rs`: every pattern of up to three units over
//! 33 grammar-significant units in all three modes, deep and wide patterns;
//! `tests/conformance_test262.rs`).
//!
//! **Not done** (the README says the same):
//!
//! - **The `ID_Start` and `ID_Continue` tables**: [`Parser::group_name`] is
//!   checked on code units below U+0080 only (a bisection over the lexer's
//!   table costs CBMC minutes, and `clazel-js-lexer` has Verus prove it
//!   total). With four units no escape reaches U+0080. The step harnesses
//!   above are also below U+0080, for the same reason.
//! - **`names_in_disjunction`** (the duplicate-name check) is not run by any
//!   harness: it recurses over a tree of at most [`super::MAX_DEPTH`] levels
//!   and no harness builds a tree. It reads the tree with iterators and
//!   inserts into `BTreeSet`s, with no arithmetic or indexing.

use super::{ClassAtomValue, Flags, Parser, RangesStep};
use crate::ast::ClassEscape;
use crate::props::SyntaxOnly;

/// A parser at any position of any pattern of at most `N` units, in the mode
/// (0: neither flag, 1: `u`, 2: `v`).
fn with_parser<const N: usize>(mode: u8, named: bool, f: impl FnOnce(Parser<'_>, usize)) {
    let data: [u16; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    let src = data.get(..len).unwrap_or_default();
    let pos: usize = kani::any();
    kani::assume(pos <= len);
    let p = Parser {
        src,
        pos,
        unicode: mode != 0,
        sets: mode == 2,
        named,
        total: if kani::any() { Some(kani::any()) } else { None },
        names: &SyntaxOnly,
        depth: 0,
        groups: 0,
        group_names: Vec::new(),
        backrefs: Vec::new(),
        named_refs: Vec::new(),
    };
    f(p, len);
}

/// [`Parser::peek_with`], [`Parser::bump_cp`], [`Parser::adv`] and
/// [`Parser::unit`] at any position of any pattern of up to 4 units.
#[kani::proof]
#[kani::unwind(6)]
fn cursor_any_4() {
    with_parser::<4>(kani::any::<u8>() % 3, false, |mut p, len| {
        let start = p.pos;
        if let Some((_, w)) = p.peek_with(kani::any()) {
            assert!(w == 1 || w == 2);
            assert!(start.saturating_add(w) <= len);
        } else {
            assert!(start == len);
        }
        let _ = p.unit(kani::any());
        let before = p.pos;
        if p.bump_cp().is_some() {
            assert!(p.pos > before && p.pos <= len);
        }
        p.adv(kani::any());
        assert!(p.pos <= len);
    });
}

/// [`Parser::digits_at`], [`Parser::scan_braces`] and
/// [`Parser::digits_greater`] at any position of any pattern of up to 6 units.
#[kani::proof]
#[kani::unwind(8)]
fn braces_any_6() {
    with_parser::<6>(0, false, |p, len| {
        let d = p.digits_at(p.pos);
        assert!(d.start == p.pos && d.start <= d.end && d.end <= len);
        if let Some((lo, hi)) = p.scan_braces() {
            assert!(lo.start <= lo.end && lo.end <= len);
            if let Some(hi) = hi {
                assert!(hi.start <= hi.end && hi.end <= len);
                let _ = p.digits_greater(&lo, &hi);
                let _ = p.digits_greater(&hi, &lo);
            }
        }
    });
}

/// [`Parser::quantifier`] at any position of any pattern of up to 6 units.
#[kani::proof]
#[kani::unwind(8)]
fn quantifier_any_6() {
    with_parser::<6>(0, false, |mut p, len| {
        let before = p.pos;
        match p.quantifier() {
            Ok(Some(q)) => {
                assert!(p.pos > before && p.pos <= len);
                assert!(q.max.is_none_or(|m| m >= q.min || q.min == u64::MAX));
            }
            Ok(None) => assert!(p.pos == before),
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::character_escape`] (the code after a `\`) at any position of any
/// pattern of up to 4 units, in each mode.
#[kani::proof]
#[kani::unwind(6)]
fn character_escape_any_4() {
    with_parser::<4>(kani::any::<u8>() % 3, kani::any(), |mut p, len| {
        let before = p.pos;
        match p.character_escape() {
            Ok(c) => {
                assert!(p.pos > before && p.pos <= len);
                assert!(c <= 0x10_FFFF);
            }
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::unicode_escape_body`], both forms, at any position of any
/// pattern of up to 8 units.
#[kani::proof]
#[kani::unwind(10)]
fn unicode_escape_any_8() {
    with_parser::<8>(1, false, |mut p, len| {
        match p.unicode_escape_body(kani::any()) {
            Ok(c) => assert!(p.pos <= len && c <= 0x10_FFFF),
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::legacy_octal`] at any octal digit of any pattern of up to 4
/// units.
#[kani::proof]
#[kani::unwind(6)]
fn legacy_octal_any_4() {
    with_parser::<4>(0, false, |mut p, len| {
        kani::assume(p.unit(0).is_some_and(|u| (0x30..=0x37).contains(&u)));
        let before = p.pos;
        let v = p.legacy_octal();
        assert!(p.pos > before && p.pos <= len && v <= 0o377);
    });
}

/// [`Parser::decimal_escape`] at any digit 1 to 9 of any pattern of up to 3
/// units, without `u` or `v` (the mode that reads the group count).
#[kani::proof]
#[kani::unwind(5)]
fn decimal_escape_any_3() {
    with_parser::<3>(0, false, |mut p, len| {
        kani::assume(p.unit(0).is_some_and(|u| (0x31..=0x39).contains(&u)));
        let before = p.pos;
        match p.decimal_escape() {
            Ok(atom) => {
                // The drop glue of a tree is recursive; CBMC need not unroll it.
                core::mem::forget(atom);
                assert!(p.pos > before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::property_escape`] at any position of any pattern of up to 4
/// units (`p{x}`: a one-character name, the lookups of `props` compared with
/// every name they hold), with `u` or `v`.
#[kani::proof]
#[kani::unwind(6)]
fn property_escape_any_4() {
    with_parser::<4>(1 + kani::any::<u8>() % 2, false, |mut p, len| {
        let before = p.pos;
        match p.property_escape(kani::any()) {
            Ok(_) => assert!(p.pos > before && p.pos <= len),
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::modifiers`] at any position of any pattern of up to 6 units.
#[kani::proof]
#[kani::unwind(8)]
fn modifiers_any_6() {
    with_parser::<6>(0, false, |mut p, len| match p.modifiers() {
        Ok(_) => assert!(p.pos <= len),
        Err(e) => assert!(e.at <= len),
    });
}

/// [`Parser::group_name`] at any position of any pattern of up to 4 units,
/// in each mode, all below U+0080: the tables of `ID_Start` and `ID_Continue`
/// above U+007F are `clazel-js-lexer`'s (Verus proves its lookup total), and a
/// table bisection costs CBMC minutes. With 4 units no escape reaches U+0080
/// either (`\u00e9` is six).
#[kani::proof]
#[kani::unwind(7)]
fn group_name_any_4() {
    with_parser::<4>(kani::any::<u8>() % 3, true, |mut p, len| {
        kani::assume(p.src.iter().all(|&u| u < 0x80));
        let before = p.pos;
        match p.group_name() {
            Ok(n) => assert!(p.pos > before && p.pos <= len && !n.is_empty()),
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Flags::parse`] on any flag string of at most 9 units.
#[kani::proof]
#[kani::unwind(11)]
fn flags_any_9() {
    let data: [u16; 9] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 9);
    let _ = Flags::parse(data.get(..len).unwrap_or_default());
}

// ---- The steps of the loops that build a tree ----
//
// The loops that collect tree nodes (`alternative`, `class_ranges`,
// `class_set_expr_body`, `class_string_disjunction`) are a `Vec::push` of
// what one step returns. The harnesses below run each step on every input
// within the bound, and check that a step that goes on consumed at least
// one code unit (so the loop ends) and kept the position inside the
// pattern. Where a step would recurse (a `(` or a `[` starts a group or a
// nested class, which parse a whole Disjunction or ClassSetExpression one
// level deeper, at most `MAX_DEPTH` levels) the harness excludes that code
// unit, and the part before the recursion has a harness of its own
// (`group_head_any_5` and its `_u_`, `_v_` forms); `class` reads only `[` and `^` before its contents.

/// [`Parser::term_leaf`] (a Term but a group or a class, which recurse, or
/// an escape, below) at any position of any pattern of up to 4 units, in
/// each mode: `^`, `$`, `.`, characters and the quantifier after them.
#[kani::proof]
#[kani::unwind(7)]
fn term_leaf_any_4() {
    with_parser::<4>(kani::any::<u8>() % 3, kani::any(), |mut p, len| {
        kani::assume(p.src.iter().all(|&u| u < 0x80));
        let before = p.pos;
        match p.term_leaf() {
            Ok(t) => {
                core::mem::forget(t);
                assert!(p.pos > before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
        core::mem::forget(p);
    });
}

/// [`Parser::atom_escape`], the read of [`Parser::escape_term`] (which then
/// reads a quantifier, `quantifier_any_6`), after the `\\` of any pattern of
/// up to 3 units below U+0080, in each mode, without named groups: `\\k` with
/// them is [`Parser::group_name`] (`group_name_any_4`) and a push.
#[kani::proof]
#[kani::unwind(6)]
fn atom_escape_any_3() {
    with_parser::<3>(kani::any::<u8>() % 3, false, |mut p, len| {
        kani::assume(p.src.iter().all(|&u| u < 0x80));
        let before = p.pos;
        match p.atom_escape_plain() {
            Ok(a) => {
                core::mem::forget(a);
                // `\c` not followed by a letter (§B.1.2†) reads nothing: the
                // term has consumed its `\`, which is the step's progress.
                assert!(p.pos >= before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
        core::mem::forget(p);
    });
}

/// [`Parser::group_head`] at a `(` of any pattern of up to 5 units below
/// U+0080, in `mode` (one harness per mode: with the mode symbolic the
/// formula took 8.5 GB).
fn group_head_in(mode: u8) {
    with_parser::<5>(mode, kani::any(), |mut p, len| {
        kani::assume(p.src.iter().all(|&u| u < 0x80));
        kani::assume(p.is(0, b'('));
        let before = p.pos;
        match p.group_head() {
            Ok(h) => {
                core::mem::forget(h);
                assert!(p.pos > before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`group_head_in`] without `u` or `v`.
#[kani::proof]
#[kani::unwind(7)]
fn group_head_any_5() {
    group_head_in(0);
}

/// [`group_head_in`] with `u`.
#[kani::proof]
#[kani::unwind(7)]
fn group_head_u_any_5() {
    group_head_in(1);
}

/// [`group_head_in`] with `v`.
#[kani::proof]
#[kani::unwind(7)]
fn group_head_v_any_5() {
    group_head_in(2);
}

/// [`Parser::class_atom`], the reads of [`Parser::class_ranges_step`], at
/// any position of any pattern of up to 3 units, without `u` and with it
/// (`v` reads class set expressions instead). `\p` and `\P` are left out:
/// [`Parser::property_escape`] has its own harness (`property_escape_any_4`),
/// and its table lookups in the same formula ran past twenty minutes.
#[kani::proof]
#[kani::unwind(6)]
fn class_atom_any_3() {
    with_parser::<3>(kani::any::<u8>() % 2, false, |mut p, len| {
        kani::assume(
            p.src
                .iter()
                .all(|&u| u < 0x80 && u != u16::from(b'p') && u != u16::from(b'P')),
        );
        kani::assume(p.unit(0).is_some());
        let before = p.pos;
        match p.class_atom_plain() {
            Ok(_) => assert!(p.pos > before && p.pos <= len),
            Err(e) => assert!(e.at <= len),
        }
    });
}

/// [`Parser::class_range`], the rest of [`Parser::class_ranges_step`]: any
/// two atoms, with and without `u`. A range is never out of order.
#[kani::proof]
fn class_range_any() {
    with_parser::<1>(kani::any::<u8>() % 2, false, |p, _| {
        let atom = || {
            if kani::any() {
                ClassAtomValue::Char(kani::any())
            } else {
                ClassAtomValue::Escape(ClassEscape::Digit)
            }
        };
        if let Ok(RangesStep::Range(x, y)) = p.class_range(atom(), atom()) {
            assert!(x <= y);
        }
    });
}

/// [`Parser::class_set_operand_leaf`], the read of
/// [`Parser::class_set_item`] (with `v`) but a nested class (which recurses,
/// bounded by `MAX_DEPTH`) and `\\q{..}` ([`Parser::class_string_disjunction`],
/// a loop that pushes one [`Parser::class_set_character`], run by
/// `class_set_range_any_3`, per iteration or stops at `|` or `}`), at any
/// position of any pattern of up to 3 units with no `\\p` or `\\P` (as for
/// `class_atom_any_3`): characters and escapes.
#[kani::proof]
#[kani::unwind(6)]
fn class_set_operand_any_3() {
    with_parser::<3>(2, false, |mut p, len| {
        kani::assume(p.src.iter().all(|&u| {
            u < 0x80 && u != u16::from(b'p') && u != u16::from(b'P') && u != u16::from(b'q')
        }));
        let before = p.pos;
        match p.class_set_operand_leaf() {
            Ok(item) => {
                core::mem::forget(item);
                assert!(p.pos > before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
        core::mem::forget(p);
    });
}

/// [`Parser::class_set_range`], the rest of [`Parser::class_set_item`]: from
/// a `-` of any pattern of up to 3 units (no `\\p`, `\\P`), after any first
/// character. A range is never out of order.
#[kani::proof]
#[kani::unwind(6)]
fn class_set_range_any_3() {
    with_parser::<3>(2, false, |mut p, len| {
        kani::assume(
            p.src
                .iter()
                .all(|&u| u < 0x80 && u != u16::from(b'p') && u != u16::from(b'P')),
        );
        kani::assume(p.is(0, b'-'));
        let before = p.pos;
        match p.class_set_range(kani::any()) {
            Ok(item) => {
                if let super::ClassSetItem::Range(a, b) = item {
                    assert!(a <= b);
                }
                // Not dropped: the drop glue of `ClassSetItem` recurses
                // through nested classes, which CBMC unrolls.
                core::mem::forget(item);
                assert!(p.pos > before && p.pos <= len);
            }
            Err(e) => assert!(e.at <= len),
        }
        core::mem::forget(p);
    });
}

/// [`Parser::enter`] and [`Parser::leave`]: the depth never passes
/// [`super::MAX_DEPTH`], whatever it was.
#[kani::proof]
fn depth_is_bounded() {
    with_parser::<1>(0, false, |mut p, _| {
        let d: usize = kani::any();
        kani::assume(d <= super::MAX_DEPTH);
        p.depth = d;
        if p.enter().is_ok() {
            assert!(p.depth <= super::MAX_DEPTH && p.depth == d + 1);
            p.leave();
        }
        assert!(p.depth == d);
    });
}
