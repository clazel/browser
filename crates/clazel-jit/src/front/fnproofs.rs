//! Proofs about the whole-function layout ([`super::fnspec`]).
//!
//! - [`lemma_erase_eval`]: erasing the operand types of every `exit`
//!   ([`super::fnspec::erase`]) changes no outcome of LIR's `eval`, at any
//!   fuel, from any state. This is modelling choice 12 of
//!   [`super::fnspec`], proven: the compiler's contract
//!   ([`super::fncontract::compiles`]) is equality with the *erased* layout,
//!   and this lemma carries every statement about the layout's `eval` over
//!   to it.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// `eval` of the erased instruction is `eval` of the instruction.
pub proof fn lemma_erase_eval(lay: lir::Layout, i: lir::Instr, st: lir::St, fuel: nat)
    ensures
        lir::eval(lay, super::fnspec::erase(i), st, fuel) == lir::eval(lay, i, st, fuel),
    decreases fuel, i,
{
    if fuel == 0 {
        return;
    }
    let f = (fuel - 1) as nat;
    match i {
        lir::Instr::Then(a, b) => {
            lemma_erase_eval(lay, *a, st, f);
            match lir::eval(lay, *a, st, f) {
                lir::Outcome::Normal(s1) => {
                    lemma_erase_eval(lay, *b, s1, f);
                },
                _ => {},
            }
            assert(lir::eval(lay, super::fnspec::erase(i), st, fuel) == lir::eval(lay, i, st, fuel));
        },
        lir::Instr::Block(bt, body) => {
            let n = st.stack.len();
            if n >= bt.params.len() {
                let st1 = st.with_stack(lir::top(st.stack, bt.params.len()));
                lemma_erase_eval(lay, *body, st1, f);
            }
            assert(lir::eval(lay, super::fnspec::erase(i), st, fuel) == lir::eval(lay, i, st, fuel));
        },
        lir::Instr::Loop(bt, body) => {
            let n = st.stack.len();
            if n >= bt.params.len() {
                let base = lir::below(st.stack, bt.params.len());
                let st1 = st.with_stack(lir::top(st.stack, bt.params.len()));
                lemma_erase_eval(lay, *body, st1, f);
                let o = lir::eval(lay, *body, st1, f);
                let ei = lir::Instr::Loop(bt, Box::new(super::fnspec::erase(*body)));
                assert(super::fnspec::erase(i) == ei);
                assert(lir::eval(lay, super::fnspec::erase(*body), st1, f) == o);
                assert(lir::eval(lay, ei, st, fuel) == lir::finish_label(
                    lay,
                    base,
                    bt.params.len(),
                    Some(ei),
                    o,
                    f,
                ));
                // `finish_label` restarts the loop itself: the erased loop
                // restarts the erased loop.
                match o {
                    lir::Outcome::Branch(l, s) => {
                        if l == 0 && s.stack.len() >= bt.params.len() && f > 0 {
                            let carried = base + lir::top(s.stack, bt.params.len());
                            lemma_erase_eval(lay, i, s.with_stack(carried), (f - 1) as nat);
                        }
                    },
                    _ => {},
                }
                assert(lir::finish_label(lay, base, bt.params.len(), Some(ei), o, f)
                    == lir::finish_label(lay, base, bt.params.len(), Some(i), o, f));
            }
            assert(lir::eval(lay, super::fnspec::erase(i), st, fuel) == lir::eval(lay, i, st, fuel));
        },
        lir::Instr::If(bt, t, e) => {
            let n = st.stack.len();
            if n >= 1 {
                match st.stack[n - 1] {
                    lir::Val::I32(c) => {
                        let chosen = if c != 0 {
                            t
                        } else {
                            e
                        };
                        let st1 = st.with_stack(lir::below(st.stack, 1));
                        lemma_erase_eval(lay, lir::Instr::Block(bt, chosen), st1, f);
                    },
                    _ => {},
                }
            }
            assert(lir::eval(lay, super::fnspec::erase(i), st, fuel) == lir::eval(lay, i, st, fuel));
        },
        lir::Instr::Exit(code, tys) => {
            assert(Seq::new(tys.len(), |j: int| lir::Ty::I64).len() == tys.len());
        },
        _ => {},
    }
}

} // verus!
