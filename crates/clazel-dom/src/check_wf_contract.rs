//! The contract of `Arena::check_wf` (Phase 7 item 7.15): a run-time test
//! of [`wf`], so that proven code can take back an arena that code outside
//! the proofs changed in between. The HTML parser lends its document to a
//! page's scripts between two runs of the tokenizer (`clazel-treebuilder`'s
//! `exec::incremental::Lent`); every mutator of `exec` keeps [`wf`], but the
//! bindings that call them are not proven, so nothing shows that they called
//! only those, each within its `requires`.
//!
//! (A module of its own, declared last, and not part of `contract`, which
//! other proofs import: an unrelated spec function there changes what the
//! solver does with the failing proofs of their mutations.)

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Contract for `Arena::check_wf() -> bool`: an answer of `true` means the
/// arena is well formed. Only soundness is promised: an answer of `false`
/// for a well-formed arena is not ruled out here (the tests check that the
/// arenas the browser makes are accepted). The arena is not changed (the
/// method takes `&self`).
pub open spec fn check_wf_ensures(doc: Document, r: bool) -> bool {
    r ==> wf(doc)
}

} // verus!
