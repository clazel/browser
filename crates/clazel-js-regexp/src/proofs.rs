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
//! - **The matcher's steps, partly** ([`crate::vm::Vm::exec_inst`]): one
//!   harness per instruction kind (CBMC does not keep a symbolic kind out of
//!   the other arms of the `match`, so one harness over every kind did not
//!   finish), each from any state of a small machine (four registers holding
//!   anything, any input of up to two units and any position in it, a stack
//!   of any bound up to 3 holding any entries): no panic or overflow, the
//!   next position is inside the input, the stack within its bound. Every
//!   kind but `One`, `Run` and `BackRef`. Also each kind of class op but the
//!   escapes ([`crate::vm::class_op_step`], the step of `class_matches`), and
//!   the captures from any registers.
//!
//! **Not done** (why `clazel-js-regexp` stays at tier 0; the README lists the
//! same):
//!
//! - `exec_inst` on `One` and `Run`: with a symbolic matcher kind CBMC also
//!   expands the case-insensitive path (`canonicalize`, `equivalents`) and the
//!   class path, and ran out of memory (5.8 GB, 20 minutes); a harness per
//!   matcher kind is the next step. `BackRef` and the class escape ops
//!   (`\d \s \w`, which share an arm with the `\p{..}` table bisection) took
//!   8 to 9 minutes each, too long for CI's crate job, and are not in it.
//! - `exec_inst` on `LookEnd` (`Vm::unwind_look`, `BtStack::commit_look`):
//!   CBMC ran out of memory (over 10 GB) even with one stack entry.
//! - `Vm::backtrack` (a harness over any stack of up to 3 entries took 5
//!   minutes) and the compiler (a harness per leaf kind ran past 20 minutes:
//!   the quantifier's counts are free there and want bounding).
//! - Case-insensitive leaves, `\p{..}` leaves, and compiling classes,
//!   modified groups and lookarounds.
//!
//! They are tested by the differential against a reference matcher
//! (`tests/differential.rs`) and `tests/tables.rs`. `Vm::run` is a loop of
//! `exec_inst` and, on a failure, `backtrack`, with every iteration counted
//! against the step budget and the interrupt hook and every push against the
//! stack bound.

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
use crate::vm::{Flow, Limits, Vm, class_op_step};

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
/// The instruction of kind `k` (a constant in each harness: CBMC does not
/// keep a symbolic kind out of the other arms of `exec_inst`).
fn any_inst(k: u8) -> Inst {
    let r = || kani::any::<u32>() % 5;
    let n = || kani::any::<usize>() % 4;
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
        16 => Inst::LookEnd { neg: true },
        18 => Inst::LookEnd { neg: false },
        _ => Inst::Match,
    }
}

/// A program holding `inst`, one empty class (the class ops have harnesses
/// of their own), one backreference list, and four registers.
fn small_program(inst: Inst) -> Program {
    Program {
        insts: vec![inst],
        classes: vec![ClassProg {
            ops: Vec::new(),
            ic: false,
            invert: false,
            word_extras: false,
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

/// One instruction of kind `k` (see [`any_inst`]) from any state of a small
/// machine.
fn exec_inst_kind(k: u8) {
    let units: [u16; 2] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 2);
    let input = units.get(..len).unwrap_or_default();
    let prog = small_program(any_inst(k));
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
    // Neither is dropped: CBMC would unroll their drop glue.
    core::mem::forget(vm);
    core::mem::forget(prog);
}

/// `^`, with and without `m`.
#[kani::proof]
#[kani::unwind(6)]
fn exec_line_start() {
    exec_inst_kind(2);
}

/// `$`, with and without `m`.
#[kani::proof]
#[kani::unwind(6)]
fn exec_line_end() {
    exec_inst_kind(3);
}

/// `\\b` and `\\B`, with and without the case-insensitive extras.
#[kani::proof]
#[kani::unwind(6)]
fn exec_word_boundary() {
    exec_inst_kind(4);
}

/// `Split` to any targets.
#[kani::proof]
#[kani::unwind(6)]
fn exec_split() {
    exec_inst_kind(6);
}

/// `Jmp` to any target.
#[kani::proof]
#[kani::unwind(6)]
fn exec_jmp() {
    exec_inst_kind(7);
}

/// `GroupOpen` of any register.
#[kani::proof]
#[kani::unwind(6)]
fn exec_group_open() {
    exec_inst_kind(8);
}

/// `GroupClose` of any capture and register, either direction.
#[kani::proof]
#[kani::unwind(6)]
fn exec_group_close() {
    exec_inst_kind(9);
}

/// `ResetCaps` over any range.
#[kani::proof]
#[kani::unwind(6)]
fn exec_reset_caps() {
    exec_inst_kind(10);
}

/// `CounterInit` of any register.
#[kani::proof]
#[kani::unwind(6)]
fn exec_counter_init() {
    exec_inst_kind(11);
}

/// `SavePos` of any register.
#[kani::proof]
#[kani::unwind(6)]
fn exec_save_pos() {
    exec_inst_kind(12);
}

/// `LoopHead` with any counter, counts and targets.
#[kani::proof]
#[kani::unwind(6)]
fn exec_loop_head() {
    exec_inst_kind(13);
}

/// `LoopEnd` with any counter, position register and head.
#[kani::proof]
#[kani::unwind(6)]
fn exec_loop_end() {
    exec_inst_kind(14);
}

/// `LookStart`, either sign, any end.
#[kani::proof]
#[kani::unwind(6)]
fn exec_look_start() {
    exec_inst_kind(15);
}

/// `Match`.
#[kani::proof]
#[kani::unwind(6)]
fn exec_match() {
    exec_inst_kind(17);
}

/// [`class_op_step`] on `op` with up to two characters and any stack of up
/// to three values. `class_matches` is a loop of it over the class's ops,
/// after one push of the character (or, with `i`, its case equivalents).
fn class_op_on(op: &ClassOp) {
    let chars: [u32; 2] = kani::any();
    let n: usize = kani::any();
    kani::assume((1..=2).contains(&n));
    let eq = chars.get(..n).unwrap_or_default();
    // Room for a push, so the `Vec`'s growth is not modelled.
    let mut st = Vec::with_capacity(4);
    let k: usize = kani::any();
    kani::assume(k <= 3);
    for _ in 0..k {
        st.push(kani::any::<bool>());
    }
    class_op_step(op, eq, kani::any(), &mut st);
    assert!(st.len() <= k.saturating_add(1));
}

/// [`class_op_step`] on a `ClassOp::Char` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_char() {
    class_op_on(&ClassOp::Char(kani::any()));
}

/// [`class_op_step`] on a `ClassOp::Range` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_range() {
    class_op_on(&ClassOp::Range(kani::any(), kani::any()));
}

/// [`class_op_step`] on a `ClassOp::Not` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_not() {
    class_op_on(&ClassOp::Not);
}

/// [`class_op_step`] on a `ClassOp::Or` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_or() {
    class_op_on(&ClassOp::Or(kani::any::<u32>() % 5));
}

/// [`class_op_step`] on a `ClassOp::And` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_and() {
    class_op_on(&ClassOp::And(kani::any::<u32>() % 5));
}

/// [`class_op_step`] on a `ClassOp::Sub` op.
#[kani::proof]
#[kani::unwind(6)]
fn class_op_sub() {
    class_op_on(&ClassOp::Sub(kani::any::<u32>() % 5));
}

/// The match's captures from any registers.
#[kani::proof]
#[kani::unwind(6)]
fn take_match_any() {
    let mut prog = small_program(Inst::Match);
    prog.capture_count = kani::any::<u32>() % 4;
    let limits = Limits::default();
    let mut vm = Vm::new(&prog, &[], &limits, None);
    for r in vm.regs.iter_mut() {
        *r = kani::any();
    }
    let m = vm.take_match(kani::any());
    assert!(m.captures.len() == prog.capture_count as usize + 1);
    core::mem::forget(m);
    core::mem::forget(vm);
    core::mem::forget(prog);
}
