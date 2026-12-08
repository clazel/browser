//! Contracts the executable tree builder must be proven to meet (Phase 4
//! items 4.9 and 4.10), stated over the spec: the exec step's `requires`
//! and `ensures` are exactly these predicates, over the views of its state.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Precondition of `step(&mut ParserBuf, Token)`: a reachable state.
pub open spec fn step_requires(p: Parser) -> bool {
    parser_wf(p)
}

/// Contract for `step`: the new state and the actions are those of the
/// spec's one-token step, for any encoding functions.
pub open spec fn step_ensures(env: EncFns, p: Parser, token: Token, out: Parser, actions: Seq<Action>) -> bool {
    (out, actions) == dispatch(env, p, token)
}

/// Contract for the whole parser `parse` over a tokenizer: the document and
/// the actions of the spec's `parse`, with `n` the tokenizer's bound on the
/// tokens it emits.
pub open spec fn parse_ensures<S>(
    env: EncFns,
    tf: TokFns<S>,
    s0: S,
    url: Seq<u32>,
    scripting: bool,
    tentative: bool,
    n: nat,
    doc: Document,
    actions: Seq<Action>,
) -> bool {
    (doc, actions) == parse(env, tf, s0, url, scripting, tentative, n)
}

/// Contract for the fragment parser `parse_fragment`.
pub open spec fn parse_fragment_ensures<S>(
    env: EncFns,
    tf: TokFns<S>,
    s0: S,
    ctx: Context,
    scripting: bool,
    n: nat,
    doc: Document,
    fragment: NodeId,
    actions: Seq<Action>,
) -> bool {
    (doc, fragment, actions) == parse_fragment(env, tf, s0, ctx, scripting, n)
}

/// From the bound `n` on, every bound gives the same whole parse:
/// `parse_steps` from parser `p` and tokenizer state `s` returns the
/// parser `q` and the actions `acts` for every bound `m >= n` (so the
/// bound never runs out: the parser stops by itself first).
pub open spec fn steps_settle<S>(env: EncFns, tf: TokFns<S>, s: S, p: Parser, q: Parser, acts: Seq<Action>, n: nat) -> bool {
    forall|m: nat| n <= m ==> #[trigger] parse_steps(env, tf, s, p, seq![], m) == (q, acts)
}

/// Contract for `exec::driver::parse_real(env, input, url, scripting,
/// tentative) -> (ParserBuf, Vec<ExecAction>)`: the document and the
/// actions are the spec's `parse` with `clazel-html`'s tokenizer
/// ([`join_fns`] over the preprocessed input, §13.2.3.5, from
/// [`join_start`]), for every bound on the tokens from some bound `n` on.
pub open spec fn parse_real_ensures(
    env: EncFns,
    input: Seq<u32>,
    url: Seq<u32>,
    scripting: bool,
    tentative: bool,
    doc: Document,
    actions: Seq<Action>,
) -> bool {
    exists|n: nat| parse_real_from(env, input, url, scripting, tentative, n, doc, actions)
}

/// [`parse_real_ensures`] from the bound `n` on.
pub open spec fn parse_real_from(
    env: EncFns,
    input: Seq<u32>,
    url: Seq<u32>,
    scripting: bool,
    tentative: bool,
    n: nat,
    doc: Document,
    actions: Seq<Action>,
) -> bool {
    forall|m: nat|
        n <= m ==> #[trigger] parse_ensures(
            env,
            join_fns(clazel_html::tokenizer::spec::preprocess(input)),
            join_start(),
            url,
            scripting,
            tentative,
            m,
            doc,
            actions,
        )
}

/// Contract for `exec::driver::parse_fragment_real(env, input, ctx,
/// scripting) -> (ParserBuf, usize, Vec<ExecAction>)`: the spec's
/// `parse_fragment` with `clazel-html`'s tokenizer, for every bound on the
/// tokens from some bound `n` on.
pub open spec fn parse_fragment_real_ensures(
    env: EncFns,
    input: Seq<u32>,
    ctx: Context,
    scripting: bool,
    doc: Document,
    fragment: NodeId,
    actions: Seq<Action>,
) -> bool {
    exists|n: nat| parse_fragment_real_from(env, input, ctx, scripting, n, doc, fragment, actions)
}

/// [`parse_fragment_real_ensures`] from the bound `n` on.
pub open spec fn parse_fragment_real_from(
    env: EncFns,
    input: Seq<u32>,
    ctx: Context,
    scripting: bool,
    n: nat,
    doc: Document,
    fragment: NodeId,
    actions: Seq<Action>,
) -> bool {
    forall|m: nat|
        n <= m ==> #[trigger] parse_fragment_ensures(
            env,
            join_fns(clazel_html::tokenizer::spec::preprocess(input)),
            join_start(),
            ctx,
            scripting,
            m,
            doc,
            fragment,
            actions,
        )
}

// ---------------------------------------------------------------------
// The incremental driver (Phase 7 item 7.15, `exec::incremental`)

/// The parser after it has been given `tokens`, one at a time, from `p`, and
/// every action the steps asked for, in order: the spec's one-token step
/// ([`dispatch`]) folded over the tokens, the last token last.
pub open spec fn dispatch_seq(env: EncFns, p: Parser, tokens: Seq<Token>) -> (Parser, Seq<Action>)
    decreases tokens.len(),
{
    if tokens.len() == 0 {
        (p, seq![])
    } else {
        let (q, a) = dispatch_seq(env, p, tokens.drop_last());
        let (r, b) = dispatch(env, q, tokens.last());
        (r, a + b)
    }
}

/// Contract for `exec::incremental::Incremental::new`: the parser is the
/// spec's initial parser (§13.2.4) for the document's URL, the scripting
/// flag and the confidence.
pub open spec fn incremental_new_ensures(url: Seq<u32>, scripting: bool, tentative: bool, p: Parser) -> bool {
    p == new_parser(url, scripting, tentative)
}

/// What one call of `exec::incremental::Incremental::pump` did, in the
/// three ways it can return. `paused` is the kind of return: 0 for "the
/// steps asked for actions" (`Pause::Actions`), 1 for "the tokenizer reached
/// the insertion point or the end of an input stream that is not closed"
/// (`Pause::InsertionPoint`), 2 for "the parser has stopped"
/// (`Pause::Stopped`).
///
/// In every case the parser after is the parser before given some tokens
/// by the spec's step, and `actions` are what those steps asked for. Which
/// tokens they are, and that they are the tokenizer's output over the
/// input, is not stated: with `document.write` editing the input stream
/// there is no spec `parse` to compare against (see the module's
/// modelling choices).
pub open spec fn incremental_pump_ensures(env: EncFns, before: Parser, after: Parser, actions: Seq<Action>, paused: nat) -> bool {
    &&& exists|tokens: Seq<Token>| #[trigger] dispatch_seq(env, before, tokens) == (after, actions)
    &&& paused == 0 ==> actions.len() > 0
    &&& paused == 1 ==> actions.len() == 0 && !after.stopped
    &&& paused == 2 ==> actions.len() == 0 && after.stopped
    &&& paused <= 2
}

/// Contract for `exec::incremental::Incremental::lend`, which hands the
/// parser's document out (to a page's scripts, Phase 7 item 7.15) and keeps
/// the rest (`exec::incremental::Lent`): the document handed out is the
/// parser's, and the parser kept is the parser before, its document as it
/// was lent.
pub open spec fn incremental_lend_ensures(before: Parser, kept: Parser, doc: Document) -> bool {
    kept == before && doc == before.doc
}

/// Contract for `exec::incremental::Lent::give_back(doc)`, which takes a
/// document back after the scripts that had it ran: taken back (`taken`),
/// the parser is the one lent with `doc` as its document, whatever the
/// scripts did to it, and that parser satisfies the invariants the step's
/// contracts need ([`parser_inv`] and [`reachable_inv`]), so the proven
/// step may go on from it. Refused, the caller gets the lent parser and the
/// document back unchanged (`Lent::give_back` returns them). Only soundness
/// is promised: a refusal of a document that would have done is not ruled
/// out here (the tests check that the documents scripts leave are taken).
pub open spec fn incremental_give_back_ensures(lent: Parser, doc: Document, taken: bool, after: Parser) -> bool {
    taken ==> {
        &&& after == Parser { doc, ..lent }
        &&& parser_inv(after)
        &&& reachable_inv(after)
    }
}

/// Contract for `exec::incremental::Incremental::append` (and
/// `exec::incremental::Lent::append`), which adds the bytes of a document's
/// response that arrived, decoded, to the end of the input stream (HTML
/// §13.2.3†: the network's characters arrive in the input stream as the
/// document is parsed, Phase 7 item 7.17). The parser is not stepped: it is
/// the parser before. Which characters the tokenizer then reads is the
/// driver's (`pump`), as for `document.write`'s `insert`.
pub open spec fn incremental_append_ensures(before: Parser, after: Parser) -> bool {
    after == before
}

} // verus!
