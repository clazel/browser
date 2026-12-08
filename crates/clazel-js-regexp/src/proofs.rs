//! Kani harnesses (Tier 1) for the matcher's small pieces. Compiled only under
//! `cargo kani`.
//!
//! - **The case tables' lookups** ([`crate::unicode`]): for every input,
//!   `Canonicalize` stays in range and never turns a non-ASCII unit into an
//!   ASCII one (§22.2.2.7.3†). That the inverse table agrees with the forward
//!   one (`equivalents` of a character's canonical form contains it) is not
//!   here: with the two bisections and a growing `Vec` it ran past ten CPU
//!   minutes in CBMC. `tests/tables.rs` checks it for every code point.
//! - **The backtrack stack** ([`crate::stack::BtStack`]): a push never grows it
//!   past its bound, says "full" exactly at the bound, and a pop returns what
//!   was pushed last; `commit_look` keeps the undo entries and drops the rest.
//! - **Reading a character** ([`crate::vm::read`]): at any position of any
//!   input of up to 3 units, forward or backward, in either mode, the new
//!   position is inside the input, moves by one or two units, and the
//!   character is a code unit or a valid code point.
//!
//! - **The matcher's steps** ([`crate::vm::Vm::exec_inst`], one instruction
//!   of every kind with any operands, and [`crate::vm::Vm::backtrack`]) from
//!   any state of a small machine (four registers holding anything, any
//!   input of up to two units and any position in it, a stack of any bound
//!   up to 3 holding any entries): no panic or overflow, the next position
//!   is inside the input, the stack within its bound. Also a class of up to
//!   three ops of every kind against any character
//!   ([`crate::vm::class_matches`]), and the captures from any registers.
//! - **The compiler** on every one-term pattern whose term is a leaf (a
//!   character, `.`, `\d \s \w` and their complements, a backreference,
//!   an assertion), alone or in one capturing group, with any quantifier and
//!   any of `m s u`: the program ends in `Match` and every register, jump
//!   target, class and backreference list an instruction names exists, so
//!   the matcher's `MatchError::Corrupt` cannot come from it.
//!
//! How the whole matcher is covered: `Vm::run` is a loop of `exec_inst` and,
//! on a failure, `backtrack`; every iteration is counted against the step
//! budget and the interrupt hook, and every push against the stack bound
//! (the stack harnesses). The compiler recurses over the tree, bounded by
//! `MAX_DEPTH`, and joins its arms with checked arithmetic and `get`.
//!
//! What is not here: case-insensitive leaves (`canonicalize` and
//! `equivalents` over the case tables: the forward lookups are proven above,
//! the inverse one ran past ten CPU-minutes), `\p{..}` leaves (a bisection
//! over the property tables), and compiling classes, modified groups and
//! lookarounds (they recurse into a class program or a Disjunction). They
//! are tested by the differential against a reference matcher
//! (`tests/differential.rs`) and `tests/tables.rs`.

use crate::stack::{BtStack, Entry};
use crate::unicode::{canonicalize_unit, simple_fold};
use crate::vm::read;

/// The non-unicode `Canonicalize` of any code unit is a code unit, and a
/// non-ASCII unit never becomes ASCII.
#[kani::proof]
#[kani::unwind(14)]
fn canonicalize_unit_any() {
    let c: u16 = kani::any();
    let r = canonicalize_unit(u32::from(c));
    assert!(r <= 0xFFFF);
    if c >= 128 {
        assert!(r >= 128);
    }
}

/// Simple case folding of any code point is a code point.
#[kani::proof]
#[kani::unwind(14)]
fn simple_fold_any() {
    let c: u32 = kani::any();
    kani::assume(c <= 0x10FFFF);
    assert!(simple_fold(c) <= 0x10FFFF);
}

fn any_entry() -> Entry {
    match kani::any::<u8>() % 4 {
        0 => Entry::Branch {
            pc: kani::any(),
            pos: kani::any(),
        },
        1 => Entry::Restore {
            reg: kani::any(),
            old: kani::any(),
        },
        2 => Entry::Run {
            pc: kani::any(),
            back: kani::any(),
            cur: kani::any(),
            limit: kani::any(),
        },
        _ => Entry::LookMark {
            neg: kani::any(),
            pc: kani::any(),
            pos: kani::any(),
        },
    }
}

/// Pushing never takes the stack past its bound, and refuses exactly when it
/// is full, whatever the bound and the entries.
#[kani::proof]
#[kani::unwind(8)]
fn stack_push_respects_the_bound() {
    let max: usize = kani::any();
    kani::assume(max <= 4);
    let mut s = BtStack::new(max);
    for i in 0..6usize {
        let before = s.len();
        let r = s.push(any_entry());
        assert!(s.len() <= max);
        if before < max {
            assert!(r.is_ok() && s.len() == before + 1);
        } else {
            assert!(r.is_err() && s.len() == before);
        }
        let _ = i;
    }
}

/// A pop returns the entry pushed last, and an empty stack returns nothing.
#[kani::proof]
#[kani::unwind(4)]
fn stack_pop_returns_the_last_push() {
    let mut s = BtStack::new(2);
    assert!(s.pop().is_none());
    let a = any_entry();
    let b = any_entry();
    assert!(s.push(a).is_ok());
    assert!(s.push(b).is_ok());
    assert!(s.pop() == Some(b));
    assert!(s.pop() == Some(a));
    assert!(s.pop().is_none());
}

/// A positive lookaround's commit removes the mark and everything above it
/// but the undo entries, and gives back the position the mark holds.
#[kani::proof]
#[kani::unwind(8)]
fn stack_commit_look_keeps_only_the_undos() {
    let mut s = BtStack::new(4);
    let below = any_entry();
    kani::assume(!matches!(below, Entry::LookMark { .. }));
    let mark_pos: usize = kani::any();
    assert!(s.push(below).is_ok());
    assert!(
        s.push(Entry::LookMark {
            neg: false,
            pc: 0,
            pos: mark_pos
        })
        .is_ok()
    );
    let a = any_entry();
    kani::assume(!matches!(a, Entry::LookMark { .. }));
    let b = any_entry();
    kani::assume(!matches!(b, Entry::LookMark { .. }));
    assert!(s.push(a).is_ok());
    assert!(s.push(b).is_ok());
    let Some((pos, _)) = s.commit_look() else {
        panic!("a mark is on the stack");
    };
    assert!(pos == mark_pos);
    // What remains above `below` is the undo entries among `a`, `b`, in order.
    let mut kept = Vec::new();
    while let Some(e) = s.pop() {
        kept.push(e);
    }
    let undos = [a, b]
        .iter()
        .filter(|e| matches!(e, Entry::Restore { .. }))
        .count();
    assert!(kept.len() == undos + 1);
    assert!(kept.last() == Some(&below));
}

/// Reading a character at any position of any input of up to 3 units.
#[kani::proof]
#[kani::unwind(6)]
fn read_any_3() {
    let units: [u16; 3] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 3);
    let input = units.get(..len).unwrap_or_default();
    let pos: usize = kani::any();
    kani::assume(pos <= len);
    let unicode: bool = kani::any();
    let back: bool = kani::any();
    match read(input, unicode, pos, back) {
        Some((ch, np)) => {
            assert!(np <= len);
            if back {
                assert!(np < pos && pos - np <= 2);
            } else {
                assert!(np > pos && np - pos <= 2);
            }
            assert!(ch <= 0x10FFFF);
            if !unicode {
                assert!(ch <= 0xFFFF && np.abs_diff(pos) == 1);
            }
        }
        None => {
            if back {
                assert!(pos == 0);
            } else {
                assert!(pos == len);
            }
        }
    }
}

// ---- The matcher's steps: one instruction, one backtrack ----
//
// `Vm::run` is a loop of `Vm::exec_inst` (one instruction) and, on a
// failure, `Vm::backtrack` (pop to the nearest choice). The harnesses below
// run each from any state of a small machine: any instruction of every
// kind with any operands, any registers, any input of up to two units and
// any position in it, and a stack of any bound up to 3 holding any entries.
// They check what the loop relies on: no panic or overflow, the next input
// position is inside the input, and the stack stays within its bound.

use crate::program::{ClassOp, ClassProg, EscKind, Inst, One, OneKind, Program};
use crate::vm::{Flow, Limits, Vm, class_matches};

/// Any one-character matcher: a character, `.`, or class 0, either way.
/// (Case-insensitive characters are compared through `canonicalize`, whose
/// tables `canonicalize_unit_any` and `simple_fold_any` cover.)
fn any_one() -> One {
    let kind = match kani::any::<u8>() % 3 {
        0 => OneKind::Char {
            c: kani::any(),
            ic: false,
        },
        1 => OneKind::Dot { all: kani::any() },
        _ => OneKind::Class(kani::any::<u32>() % 2),
    };
    One {
        kind,
        back: kani::any(),
    }
}

/// Any instruction, every kind, with any operands (registers and targets
/// below 4, counts below 4, so that the operands sometimes name nothing).
/// The instructions of group `g`: 0 reads characters (`One`, `Run`), 1 the
/// assertions and the backreference, 2 jumps, splits and the register ones,
/// 3 loops, lookarounds and `Match`.
fn any_inst(g: u8) -> Inst {
    let r = || kani::any::<u32>() % 5;
    let n = || kani::any::<usize>() % 4;
    let k = match g {
        0 => kani::any::<u8>() % 2,
        1 => 2 + kani::any::<u8>() % 4,
        2 => 6 + kani::any::<u8>() % 7,
        _ => 13 + kani::any::<u8>() % 5,
    };
    match k {
        0 => Inst::One(any_one()),
        1 => Inst::Run {
            one: any_one(),
            min: n(),
            max: n(),
        },
        2 => Inst::LineStart {
            multiline: kani::any(),
        },
        3 => Inst::LineEnd {
            multiline: kani::any(),
        },
        4 => Inst::WordBoundary {
            neg: kani::any(),
            extras: kani::any(),
        },
        5 => Inst::BackRef {
            id: kani::any::<u32>() % 2,
            ic: false,
            back: kani::any(),
        },
        6 => Inst::Split {
            first: r(),
            second: r(),
        },
        7 => Inst::Jmp(r()),
        8 => Inst::GroupOpen { reg: r() },
        9 => Inst::GroupClose {
            cap: r(),
            reg: r(),
            back: kani::any(),
        },
        10 => Inst::ResetCaps {
            first: r(),
            last: r(),
        },
        11 => Inst::CounterInit { reg: r() },
        12 => Inst::SavePos { reg: r() },
        13 => Inst::LoopHead {
            counter: r(),
            min: n(),
            max: n(),
            greedy: kani::any(),
            body: r(),
            exit: r(),
        },
        14 => Inst::LoopEnd {
            counter: r(),
            pos_reg: r(),
            min: n(),
            head: r(),
        },
        15 => Inst::LookStart {
            neg: kani::any(),
            end: r(),
        },
        16 => Inst::LookEnd { neg: kani::any() },
        _ => Inst::Match,
    }
}

/// Any class op of every kind (no `\p{..}`, whose tables are a bisection;
/// counts below 4).
fn any_class_op() -> ClassOp {
    match kani::any::<u8>() % 7 {
        0 => ClassOp::Char(kani::any()),
        1 => ClassOp::Range(kani::any(), kani::any()),
        2 => ClassOp::Esc {
            kind: match kani::any::<u8>() % 3 {
                0 => EscKind::Digit,
                1 => EscKind::Space,
                _ => EscKind::Word,
            },
            neg: kani::any(),
        },
        3 => ClassOp::Not,
        4 => ClassOp::Or(kani::any::<u32>() % 4),
        5 => ClassOp::And(kani::any::<u32>() % 4),
        _ => ClassOp::Sub(kani::any::<u32>() % 4),
    }
}

/// A class of up to three ops, case-sensitive.
fn any_class() -> ClassProg {
    let mut ops = vec![any_class_op(), any_class_op(), any_class_op()];
    ops.truncate(kani::any::<usize>() % 4);
    ClassProg {
        ops,
        ic: false,
        invert: kani::any(),
        word_extras: kani::any(),
    }
}

/// A program holding `inst`, one class (any, if `class`, else empty), one
/// backreference list, and four registers.
fn small_program(inst: Inst, class: bool) -> Program {
    Program {
        insts: vec![inst],
        classes: vec![if class {
            any_class()
        } else {
            ClassProg {
                ops: Vec::new(),
                ic: false,
                invert: false,
                word_extras: false,
            }
        }],
        backrefs: vec![vec![kani::any::<u32>() % 3]],
        regs: 4,
        capture_count: 1,
        unicode: kani::any(),
        group_names: Vec::new(),
    }
}

/// Any entry whose positions are at most `len`.
fn any_entry_within(len: usize) -> Entry {
    let e = any_entry();
    match e {
        Entry::Branch { pos, .. } | Entry::LookMark { pos, .. } => kani::assume(pos <= len),
        Entry::Run { cur, limit, .. } => kani::assume(cur <= len && limit <= len),
        Entry::Restore { .. } => {}
    }
    e
}

/// Fill the machine's registers with anything and its stack with up to two
/// entries (positions inside the input), under a bound of at most 3.
fn arbitrary_state(vm: &mut Vm<'_, '_>, len: usize) {
    for r in vm.regs.iter_mut() {
        *r = kani::any();
    }
    // Room for every push of one step, so the `Vec`'s growth is not modelled
    // (`BtStack::push` checks the bound before it pushes).
    vm.stack.reserve(4);
    let k: usize = kani::any();
    kani::assume(k <= 2);
    for _ in 0..k {
        let _ = vm.stack.push(any_entry_within(len));
    }
}

/// One instruction of group `g` (see [`any_inst`]) from any state of a
/// small machine.
fn exec_inst_group(g: u8) {
    let units: [u16; 2] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let input = units.get(..len).unwrap_or_default();
    let prog = small_program(any_inst(g), g == 0);
    let max: usize = kani::any();
    kani::assume(max <= 3);
    let limits = Limits {
        max_stack: max,
        max_steps: Some(kani::any()),
    };
    let mut vm = Vm::new(&prog, input, &limits, None);
    arbitrary_state(&mut vm, len);
    let pos: usize = kani::any();
    kani::assume(pos <= len);
    let Some(inst) = prog.insts.first() else {
        return;
    };
    let r = vm.exec_inst(inst, 0, pos);
    assert!(vm.stack.len() <= max);
    if let Ok(Flow::Go(_, q)) = r {
        assert!(q <= len);
    }
    core::mem::forget(prog);
}

/// `One` and `Run`, with any one-character matcher (a class of up to three
/// ops included).
#[kani::proof]
#[kani::unwind(6)]
fn exec_inst_chars() {
    exec_inst_group(0);
}

/// `^`, `$`, `\b`, `\B` and backreferences (to any registers).
#[kani::proof]
#[kani::unwind(6)]
fn exec_inst_assertions() {
    exec_inst_group(1);
}

/// Jumps, splits, groups, capture resets and counters.
#[kani::proof]
#[kani::unwind(6)]
fn exec_inst_control() {
    exec_inst_group(2);
}

/// Loop heads and ends, lookaround starts and ends, and `Match`.
#[kani::proof]
#[kani::unwind(6)]
fn exec_inst_loops() {
    exec_inst_group(3);
}

/// One backtrack from any stack of up to three entries (positions inside the
/// input) and any registers: the resumed position is inside the input.
#[kani::proof]
#[kani::unwind(6)]
fn backtrack_any() {
    let units: [u16; 2] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let input = units.get(..len).unwrap_or_default();
    let prog = small_program(Inst::Match, false);
    let limits = Limits {
        max_stack: 3,
        max_steps: Some(kani::any()),
    };
    let mut vm = Vm::new(&prog, input, &limits, None);
    for r in vm.regs.iter_mut() {
        *r = kani::any();
    }
    let k: usize = kani::any();
    kani::assume(k <= 3);
    for _ in 0..k {
        let _ = vm.stack.push(any_entry_within(len));
    }
    if let Ok(Some((_, q))) = vm.backtrack() {
        assert!(q <= len);
    }
    assert!(vm.stack.len() <= 3);
    let _ = vm.unwind_look();
    core::mem::forget(prog);
}

/// A class of up to three ops against any character.
#[kani::proof]
#[kani::unwind(6)]
fn class_matches_any() {
    let cls = any_class();
    // Room for every push of three ops, so the harness does not model the
    // `Vec`s' growth (which `class_matches` leaves to `Vec`).
    let mut eq = Vec::with_capacity(4);
    let mut st = Vec::with_capacity(4);
    let _ = class_matches(&cls, kani::any(), kani::any(), &mut eq, &mut st);
    core::mem::forget(cls);
}

/// The match's captures from any registers.
#[kani::proof]
#[kani::unwind(6)]
fn take_match_any() {
    let mut prog = small_program(Inst::Match, false);
    prog.capture_count = kani::any::<u32>() % 4;
    let limits = Limits::default();
    let mut vm = Vm::new(&prog, &[], &limits, None);
    for r in vm.regs.iter_mut() {
        *r = kani::any();
    }
    let m = vm.take_match(kani::any());
    assert!(m.captures.len() == prog.capture_count as usize + 1);
    core::mem::forget(m);
    core::mem::forget(prog);
}

// ---- The compiler, on one term ----
//
// `compile` recurses over the tree (bounded by `MAX_DEPTH`) and emits
// instructions into a `Vec`. This harness compiles every one-term pattern
// whose term is a leaf, with any quantifier and any flags: a character,
// `.`, `\d \s \w` and their complements, a backreference by number (to a
// group that exists or not), and each assertion, optionally inside one
// capturing group. That is every arm of `term`, `kind`, `quantified`,
// `one_of`, `atom` (but classes, modified groups and lookarounds, which
// recurse into a class program or a Disjunction), `backref`, `group` and
// the register and instruction counters.

use crate::ast::{
    Alternative, Assertion, Atom, ClassEscape, Disjunction, Group, Pattern, Quantifier, Term,
    TermKind,
};
use crate::compile::compile;
use crate::flags::Flags;

fn leaf_kind() -> TermKind {
    match kani::any::<u8>() % 7 {
        0 => TermKind::Atom(Atom::Char(kani::any())),
        1 => TermKind::Atom(Atom::Dot),
        2 => TermKind::Atom(Atom::Escape(match kani::any::<u8>() % 6 {
            0 => ClassEscape::Digit,
            1 => ClassEscape::NotDigit,
            2 => ClassEscape::Space,
            3 => ClassEscape::NotSpace,
            4 => ClassEscape::Word,
            _ => ClassEscape::NotWord,
        })),
        3 => TermKind::Atom(Atom::BackReference(kani::any::<u32>() % 3)),
        _ => TermKind::Assertion(match kani::any::<u8>() % 4 {
            0 => Assertion::Start,
            1 => Assertion::End,
            2 => Assertion::WordBoundary,
            _ => Assertion::NotWordBoundary,
        }),
    }
}

fn any_quantifier() -> Option<Quantifier> {
    if kani::any() {
        Some(Quantifier {
            min: kani::any(),
            max: if kani::any() { Some(kani::any()) } else { None },
            greedy: kani::any(),
        })
    } else {
        None
    }
}

fn one_term(kind: TermKind) -> Disjunction {
    Disjunction {
        alternatives: vec![Alternative {
            terms: vec![Term {
                kind,
                quantifier: any_quantifier(),
            }],
        }],
    }
}

/// `compile` on a one-term pattern (the term a leaf, or one group around a
/// leaf), with any quantifiers and any flags.
#[kani::proof]
#[kani::unwind(6)]
fn compile_one_term_any() {
    let in_group: bool = kani::any();
    let leaf = leaf_kind();
    let disjunction = if in_group {
        one_term(TermKind::Atom(Atom::Group(Group {
            index: Some(1),
            name: None,
            body: one_term(leaf),
        })))
    } else {
        one_term(leaf)
    };
    let pattern = Pattern {
        disjunction,
        capture_count: u32::from(in_group),
        group_names: Vec::new(),
    };
    let flags = Flags {
        has_indices: false,
        global: false,
        ignore_case: false,
        multiline: kani::any(),
        dot_all: kani::any(),
        unicode: kani::any(),
        unicode_sets: false,
        sticky: false,
    };
    if let Ok(prog) = compile(&pattern, flags) {
        // The program ends in `Match`, every register an instruction names
        // exists and every jump lands on an instruction, so the matcher's
        // `Corrupt` is not reachable from it.
        assert!(matches!(prog.insts.last(), Some(Inst::Match)));
        let n = prog.insts.len();
        let r = |x: &u32| (*x as usize) < prog.regs;
        let t = |x: &u32| (*x as usize) < n;
        for i in &prog.insts {
            let ok = match i {
                Inst::Split { first, second } => t(first) && t(second),
                Inst::Jmp(x) => t(x),
                Inst::GroupOpen { reg } | Inst::CounterInit { reg } | Inst::SavePos { reg } => {
                    r(reg)
                }
                Inst::GroupClose { cap, reg, .. } => {
                    r(reg) && (*cap as usize).saturating_mul(2).saturating_add(1) < prog.regs
                }
                Inst::LoopHead {
                    counter,
                    body,
                    exit,
                    ..
                } => r(counter) && t(body) && t(exit),
                Inst::LoopEnd {
                    counter,
                    pos_reg,
                    head,
                    ..
                } => r(counter) && r(pos_reg) && t(head),
                Inst::LookStart { end, .. } => t(end),
                Inst::One(One {
                    kind: OneKind::Class(c),
                    ..
                })
                | Inst::Run {
                    one:
                        One {
                            kind: OneKind::Class(c),
                            ..
                        },
                    ..
                } => (*c as usize) < prog.classes.len(),
                Inst::BackRef { id, .. } => (*id as usize) < prog.backrefs.len(),
                _ => true,
            };
            assert!(ok);
        }
        core::mem::forget(prog);
    }
    core::mem::forget(pattern);
}
