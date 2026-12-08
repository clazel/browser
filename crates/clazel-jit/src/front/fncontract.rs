//! What the executable whole-function compiler ([`super::fnemit`]) must
//! satisfy, in terms of [`super::fnspec`] (CLAUDE.md rule 3: written before
//! the compiler).
//!
//! # The statement
//!
//! [`compiles`]`(c, n, starts)` says that the executable instruction `n` is
//! the layout of the bytecode code `c` ([`super::fnspec::fn_body`], with exit
//! types erased, modelling choice 12), and that `starts[p]` is the resume
//! index of `p` exactly when `p` is a start. The host enters only with such
//! an index, and runs in the interpreter the op whose `pc` the code left in
//! local [`super::fnspec::pc_local`].
//!
//! The executable compiler reads `clazel-js-vm`'s executable bytecode
//! (`bytecode::Instr`, with `u32` operands), which has no view to the spec's
//! [`js::Op`]; [`ops_agree`] is the bridge the statement is written over.
//!
//! Two executable cases the spec's `Code` does not have are stops: a
//! `LoadConst` whose constant is not a value (the interpreter fails on it;
//! the spec's pool holds only values), and an op of the executable bytecode
//! that the spec's op list does not have yet.
//!
//! # What is not stated (and not proven)
//!
//! - The executable compiler is **not yet proven** to satisfy [`compiles`];
//!   its tests compare compiled runs with the interpreter. The safety of
//!   running what it emits does not rest on it: every blob is the back end's
//!   proven translation of a `Node`, which the validator accepts (J.9's
//!   theorem), and it is validated again before it is mapped.
//! - That the body refines a sequence of `step`s: [`super::fnspec`]'s "What is
//!   not here".

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// The bytecode code `c` and the executable ops agree: `ops` is `c.ops`,
/// op by op, under the view `view` (the executable bytecode with `u32`
/// operands as the spec's `nat`s).
pub open spec fn ops_agree(c: js::Code, view: Seq<js::Op>) -> bool {
    view == c.ops
}

/// **The compiler's contract**: `n` is the erased layout of `c`, and
/// `starts` (one entry per `pc`, the end included) gives the resume index of
/// each start and nothing for any other `pc`.
pub open spec fn compiles(c: js::Code, n: lir::Instr, starts: Seq<Option<nat>>) -> bool {
    &&& n == super::fnspec::erase(super::fnspec::fn_body(c))
    &&& starts.len() == c.ops.len() + 1
    &&& forall|p: int|
        0 <= p < starts.len() ==> #[trigger] starts[p] == if super::fnspec::is_start(c, p as nat) {
            Some(super::fnspec::resume_index(c, p as nat))
        } else {
            None
        }
}

} // verus!
