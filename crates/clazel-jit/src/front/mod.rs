//! The JS front end (docs/phases/jit.md item J.10): bytecode → LIR, with a
//! proof per op that the LIR **refines `clazel-js-vm`'s `step`**. It sits
//! above LIR, so what it proves holds on both instruction sets: it stops at
//! LIR and needs nothing from the back ends' control flow.
//!
//! The first slice (handler exits, moves and constants, the nullish jumps,
//! small-integer `Add`/`Sub`/`Mul`) was written contract first (CLAUDE.md
//! rule 3): [`spec`] and [`contract`], the statement, came in their own
//! commit, before any lowering. The second slice does not touch the
//! statement; it adds lowerings for the int32 cases of the comparisons,
//! truthiness, unary and bitwise ops (below), and the lemma they rest on:
//! the semantics compares and truncates the doubles int32s stand for, which
//! [`numord`] shows is order, equality and the identity of the integers.
//!
//! # The statement
//!
//! - [`spec`]: **what the front end is about.** The relation between a
//!   bytecode machine state and a LIR state (the shared frame layout of
//!   phase-7.md "Shapes fixed here for the JIT": the value stack is LIR's
//!   region 0, the frame base is local 0), the exit protocol (the exit code
//!   names the handler, the operand is `pc`), and the per-op outcome a
//!   lowering must have. Read its header first: it lists the modelling
//!   choices, among them the one hypothesis about code outside this crate,
//!   `handler_complete` (not an axiom; this crate has no `axioms.rs`).
//! - [`contract`]: the refinement statement, [`contract::lowers`].
//!
//! # The lowerings and their proofs
//!
//! - [`lower`]: the lowerings, as spec functions (`lower`, `lowered`). There
//!   is no executable emitter yet: `lir::Instr` holds `nat`s and `Seq`s, so
//!   building it needs an executable mirror like [`crate::spec::Op`] first.
//! - Proofs, bottom up: [`lirmem`] (LIR's byte memory), [`run`] (running a
//!   list of simple instructions), [`frame`] (a frame slot's address, load
//!   and store under the relation), [`proofs`] (the handler exit, constants,
//!   copies and jumps), [`arith`] (what LIR computes on NaN-boxed int32s,
//!   against `arith_add`, `arith_sub`, `arith_mul`), [`trace`] (the blocks of
//!   the integer lowerings), [`intops`] (the integer lowerings), [`numord`]
//!   (`f64_of_int` on int32s is strictly order-preserving, injective, and
//!   `ToInt32` inverts it), [`blocks`] (a guard flag, a guard exit, then the
//!   rest; generic binary and unary lowerings over a value block),
//!   [`intcmp`], [`bitops`], [`ushr`], [`unops`] and [`truth`] (the second
//!   slice's lowerings and their proofs), [`dblops`] (the double fast path),
//!   [`dispatch`] (`lemma_lower_refines`, by cases on the op).
//!
//! # What is proven (Verus, no axiom; hypotheses `handler_complete`, `fp_is_number` and `cvt_is_number`)
//!
//! `lemma_lower_refines`: for every op [`lower::lowered`] holds of, the
//! lowering satisfies [`contract::lowers`]:
//!
//! - **every handler-class op** (`Exp`, `LooseEq`, `LooseNe`, `TypeOf`,
//!   `InstanceOf`, `HasProperty`, `DeleteProp`, `GetGlobal`, `SetGlobal`,
//!   `NewObject`, `NewArray`, `NewEnv`, `NewClosure`, `New`, `CallSpread`,
//!   `GetIterator`, `IterNext`, `IterClose`, `Yield`, `Await`, `Throw`,
//!   `ThrowError`): an exit to its handler;
//! - **moves, constants and register loads**: `Nop`, `Move`, `LoadConst`,
//!   `LoadInt`, `LoadUndefined`, `LoadNull`, `LoadBool`, `LoadHole`,
//!   `GetThis`, `GetCallee`;
//! - **jumps**: `Jump`, `JumpIfUndefined`, `JumpIfNotUndefined`,
//!   `JumpIfNullish`, `JumpIfNotNullish` (a `br` or `br_if` to the label the
//!   whole-function layout will give the target);
//! - **`Add`, `Sub`, `Mul`, `Div` on two Numbers that are not both int32s**
//!   ([`dblops`]): an int32 operand is converted (`f64.convert_i32_s`; that
//!   this is the semantics' conversion is the hypothesis
//!   [`spec::cvt_is_number`], modelling choice 10), then LIR's `f64`
//!   operator, a NaN result made canonical, is stored; that this is the
//!   Number operation is the hypothesis [`spec::fp_is_number`] (modelling
//!   choice 9), as the two semantics' roundings are both uninterpreted.
//! - **small-integer `Add`, `Sub`, `Mul`**: two int32 operands and an int32
//!   result (and, for `Mul`, not `-0`) are computed inline; every other case
//!   (an overflow, a non-Number, `Div` of two int32s) is an exit to the
//!   op's handler, relying on `handler_complete`.
//! - **int32 comparisons** `Lt`, `Le`, `Gt`, `Ge`, `StrictEq`, `StrictNe`
//!   ([`intcmp`]): two int32 operands are compared as integers (the
//!   `Number::lessThan` and `Number::equal` of the doubles they stand for are
//!   `<` and `==`, [`numord`]) and the encoded boolean stored; anything else
//!   exits, which for `StrictEq` and `StrictNe` includes cases where
//!   `fast_path` holds and relies on `handler_complete`.
//! - **truthiness** `Not`, `JumpIfTrue`, `JumpIfFalse` ([`truth`]) on a
//!   boolean or an int32; anything else exits (`undefined`, `null` and
//!   doubles included, again by `handler_complete`).
//! - **int32 unary ops** `Inc`, `Dec`, `Neg`, `BitNot` ([`unops`]): the
//!   operand is an int32 whose result is an int32 (not `2^31 - 1` for `Inc`,
//!   not `-2^31` for `Dec`, neither `0` (that is `-0`) nor `-2^31` for `Neg`);
//!   everything else exits.
//! - **int32 bitwise ops and shifts** `BitAnd`, `BitOr`, `BitXor`, `Shl`,
//!   `Shr` ([`bitops`]) and `UShr` ([`ushr`]), on two int32 operands
//!   (`ToInt32` of an int32 is the identity, [`numord`]); `UShr` only when
//!   the result is below `2^31` (otherwise it is a double); the rest exits.
//!
//! **Property access through inline caches** ([`propspec`], [`proplower`],
//! [`propproofs`]): `lemma_lower_prop_refines` proves that the lowerings of
//! `GetProp` and `SetProp` satisfy [`contract::lowers_p`], the statement
//! over [`propspec::rel_p`], which adds to [`spec::rel`] the heap (an object
//! table in region 1, the slot store in region 2) and the running function's
//! cache table (region 3). The lowering finds the object register's entry,
//! tests the cache entry against it (reference, non-empty cache entry, shape,
//! slot in range; for a set, also not an array's), and on a hit loads the
//! slot into the destination register or stores the value register into it;
//! every other case exits to the op's handler (`handler_complete` again).
//!
//! **Calls through a call cache** ([`callspec`], [`calllower`],
//! [`callproofs`]): `lemma_lower_call_refines` proves that the lowering of
//! `Call` satisfies [`contract::lowers_c`], the statement over
//! [`callspec::rel_c`], which adds to [`spec::rel`] the call cache in region
//! 4 (a permission word, the frame base, one entry per call site naming a
//! fast-callable callee with its code, parameter and register counts). When
//! the host allows calls and the callee register is the site's cached
//! callee, with no more arguments than parameters, at most 16 parameter and
//! register slots, and a frame that fits the region, the code writes the
//! callee's frame after the caller's exactly as `step`'s fast path pushes it
//! ([`js::pushed_region`]), moves the frame base in local 0, and leaves
//! through the call exit, whose state is related to `step`'s after the call;
//! every other case exits to the `Call`'s handler from the state as it was.
//!
//! The proofs add no axiom; their hypotheses are `handler_complete` and
//! `fp_is_number` and `cvt_is_number`, all antecedents of
//! [`contract::lowers`], [`contract::lowers_p`] and [`contract::lowers_c`],
//! so the guarantee is
//! conditional on them. The facts about `f64_of_int` are theorems about its
//! definition, not axioms.
//!
//! # What is not
//!
//! - **Not lowered** (each is a later slice, with its reason):
//!   - Doubles outside the fast path of `Add`, `Sub`, `Mul` and `Div`: a
//!     `Div` of two int32s, and the doubles of the comparisons,
//!     `Inc`, `Dec`, `Neg`, the bitwise ops and the shifts, exit; `Mod` and
//!     `ToNumeric` have no lowering yet (LIR has no integer `rem` for `Mod`;
//!     `ToNumeric` of an int32 is a copy, simply not done yet).
//!   - The cases of `StrictEq`/`StrictNe` and the truthiness ops that need no
//!     heap (`undefined`, `null`, a boolean against a boolean, doubles) exit
//!     rather than being computed inline; only two int32s, or a boolean or an
//!     int32 to test, are.
//!   - **Element access** (`GetElem`, `SetElem`) and the environment ops:
//!     [`propspec`] gives cells their property slots in LIR's memory, not
//!     their elements or environment slots.
//!   - `Return` (it reads the caller's call op for its destination, which
//!     has no byte home), the other calls (`CallSpread`, `New`, ...), a
//!     `Call` of a native, bound or sloppy function (it exits),
//!     `GetException`, `GetArgc` (they read state with no byte home yet),
//!     and `ThrowIfHole`.
//!   - `Loop` has no per-op lowering (it reads the termination flag and
//!     counts a back-edge, neither of which is frame state). The
//!     whole-function layout compiles it instead, as a back-edge that
//!     spends a fuel local the host sets from the VM's step budget
//!     ([`fnspec`]'s modelling choice 10); stated, not proven.
//!   - The newer bytecode ops of the unmerged branches (#224, #227, #230,
//!     #234): they are not in `main`'s `step`.
//! - **The whole function is stated, not proven.** [`fnspec`] lays out a
//!   function's ops ([`fnspec::fn_body`]), [`fncontract`] states what the
//!   executable compiler [`fnemit`] must produce, and [`fnemit`] is written to
//!   it but not proven to meet it; nor is the body proven to refine a
//!   sequence of `step`s (the per-op proofs compose only on paper so far).
//!   Composing them needs one more fact the per-op statements do not give:
//!   that the lowerings of the other ops leave regions 1 to 4 alone
//!   ([`contract`]'s "Property access").
//!   Compiled code runs (`crate::jitrt`), and the evidence for it is the
//!   comparison with the interpreter (`tests/jit_run.rs`, Test262).
//! - **The LIR is not shown to type-check** with `clazel-lir`'s `tc`; the
//!   proofs show directly that it is never stuck from a related state.
//! - **No tier is claimed.** `tier` stays 0 (CLAUDE.md rule 7).

pub mod arith;
pub mod bitops;
pub mod blocks;
pub mod calllower;
pub mod callproofs;
pub mod callspec;
pub mod contract;
pub mod dblops;
pub mod dispatch;
pub mod fncontract;
pub mod fnverify;
pub mod fnemit;
pub mod fnproofs;
pub mod fnspec;
pub mod frame;
pub mod intcmp;
pub mod intops;
pub mod lirmem;
pub mod lower;
pub mod numord;
pub mod proofs;
pub mod proplower;
pub mod propproofs;
pub mod propspec;
pub mod run;
pub mod spec;
pub mod trace;
pub mod truth;
pub mod unops;
pub mod ushr;
