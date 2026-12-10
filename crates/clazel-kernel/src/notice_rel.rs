//! Phase-7.md 7.0(g): the "this page stopped responding" notice.
//! `theorem_not_responding` (its statement is in `statements.rs`), and the
//! two unwinding lemmas for the host's `RendererUnresponsive`: kept in both
//! runs for its own domain, it gives the same outputs and changes no state;
//! of another domain, it changes no state and sends that domain nothing.

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// **`theorem_not_responding`**.
pub proof fn theorem_not_responding(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat)
    ensures
        crate::statements::not_responding_statement(rules, urls, fetch, s, id),
{
}

/// The shape of the step: no state change, and nothing but notices. For the
/// theorems that go through every event.
pub proof fn lemma_unresponsive_shape(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event)
    requires
        e is RendererUnresponsive,
    ensures
        step(rules, urls, fetch, s, e).0 == s,
        forall|k: int| 0 <= k < step(rules, urls, fetch, s, e).1.len() ==> (#[trigger] step(rules, urls, fetch, s, e).1[k]) is NotResponding,
{
    let id = e->RendererUnresponsive_id;
    assert(step(rules, urls, fetch, s, e) == renderer_unresponsive(s, id));
}

/// A `RendererUnresponsive` of a renderer of `d`, kept in both runs: the same
/// outputs, and the states (unchanged) still related.
pub proof fn lemma_d_unresponsive(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, d: crate::domain::Domain, s1: State, s2: State, id: nat)
    requires
        crate::noninterference::rel(rules, urls, d, s1, s2),
        crate::domain::event_domain(rules, s1, Event::RendererUnresponsive { id }) == Some(d),
    ensures
        step(rules, urls, fetch, s1, Event::RendererUnresponsive { id }).1 == step(rules, urls, fetch, s2, Event::RendererUnresponsive { id }).1,
        crate::noninterference::rel(
            rules,
            urls,
            d,
            step(rules, urls, fetch, s1, Event::RendererUnresponsive { id }).0,
            step(rules, urls, fetch, s2, Event::RendererUnresponsive { id }).0,
        ),
{
    let bytes = Seq::<u8>::empty();
    assert(crate::domain::event_domain(rules, s1, Event::FromRenderer { id, bytes }) == Some(d));
    crate::unwinding_d::lemma_d_sender(rules, urls, d, s1, s2, id, bytes);
    let i1 = find_by_id(s1.renderers, id, 0)->Some_0;
    let i2 = find_by_id(s2.renderers, id, 0)->Some_0;
    assert(s1.renderers[i1] == s2.renderers[i2]);
    assert(s1.viewports == s2.viewports);
}

/// `lemma_local_respect` for another domain's `RendererUnresponsive`: no
/// state changes, and its one output, the notice, is addressed by the tab of
/// a renderer of another domain, which no renderer of `d` shares.
pub proof fn lemma_local_respect_unresponsive(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, d: crate::domain::Domain, s1: State, s2: State, e: Event)
    requires
        crate::noninterference::rel(rules, urls, d, s1, s2),
        crate::noninterference::other_domain_local(rules, urls, d, s1, e),
        e is RendererUnresponsive,
    ensures
        crate::noninterference::local_respect_statement(rules, urls, fetch, d, s1, s2, e),
{
    let id = e->RendererUnresponsive_id;
    let bytes = Seq::<u8>::empty();
    let d2 = crate::domain::event_domain(rules, s1, e)->Some_0;
    assert(crate::domain::event_domain(rules, s1, Event::FromRenderer { id, bytes }) == Some(d2));
    crate::unwinding_b::lemma_b_sender(rules, urls, d, s1, s2, id, bytes, d2);
    let i1 = find_by_id(s1.renderers, id, 0)->Some_0;
    let r = s1.renderers[i1];
    let (s1b, o1) = step(rules, urls, fetch, s1, e);
    assert(s1b == s1);
    assert(s1.renderers.contains(r));
    reveal(Seq::filter);
    assert forall|k: int| 0 <= k < o1.len() implies !crate::noninterference::addressed_to(rules, d, s1, s1b, #[trigger] o1[k]) by {
        assert(o1[k] == Output::NotResponding { tab: r.tab });
        if crate::noninterference::addressed_to(rules, d, s1, s1b, o1[k]) {
            let q = choose|q: Renderer|
                (s1.renderers.contains(q) || s1b.renderers.contains(q)) && (if o1[k] is Show || o1[k] is Paint || o1[k] is GpuStopped || o1[k] is NotResponding {
                    q.tab == crate::domain::output_id(o1[k])
                } else {
                    q.id == crate::domain::output_id(o1[k])
                }) && crate::domain::domain_of_renderer(rules, q) == d;
            crate::unwind_base::lemma_same_tab_same_renderer(urls, s1.renderers, s1.next_id, q, r);
        }
    }
    crate::gpu_rel::lemma_filter_none(o1, |o: Output| crate::noninterference::addressed_to(rules, d, s1, s1b, o));
}

} // verus!
