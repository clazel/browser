//! The statements of item 2.11's theorems, as predicates, committed before
//! their proofs (CLAUDE.md rule 3). `theorems.rs` proves each one as a
//! `theorem_*` lemma whose `ensures` is exactly the predicate here; this file
//! is what a reader checks.
//!
//! Corrections to the plan's text, each with its argument (the
//! counterexamples are `example_*` lemmas in `counterexamples.rs`):
//!
//! - `theorem_cookie_integrity`: the plan says the jar is "either unchanged
//!   or 6265bis storage applied". A `CookieGet` also updates the
//!   last-access-time of the cookies it returns (§5.8.3 step 5), which is
//!   neither; so a third alternative, the retrieval's own
//!   `jar_after_retrieval`, is allowed. Every cookie call also evicts expired
//!   cookies first, which the plan's "except expiry at Tick" omits.
//! - `theorem_cookie_noninterference`: see `noninterference.rs` and
//!   `counterexamples.rs`: the user may only navigate a tab that is open, and
//!   the network shell may only report on a connection that is open
//!   (`user_tabs_open`; item 3.7). (A second correction, that no renderer is on a
//!   public-suffix host, was first a hypothesis and is now closed in the
//!   kernel: such documents are cookie-averse.)

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// `theorem_reply_only_to_sender`: the `ToRenderer` outputs of a
/// `FromRenderer(id, _)` event are for `id`, or for the renderer spawned in
/// that step (id `next_id`, with a `Spawn` among the outputs); a `Spawn` is
/// for `next_id`; a `Kill` is for `id`. Item 3.7: it never gives a `Send` (a
/// frame from a renderer is never a wire byte); a `Connect` is for a
/// connection opened in this step (an id from `next_conn` on, below the new
/// counter); and a `Close` is for a connection of the sender's own tab (a
/// navigation it starts replaces its tab's in-flight one, or it is killed and
/// takes its tab's connections with it). Item 4.12: a `Show` is for the
/// sender's own tab. Item 5.18: a `ToGpu` is for the GPU process of the
/// renderer spawned in that step (its `Spawn` with the GPU policy among the
/// outputs), and a renderer's frame never gives a `Paint`.
pub open spec fn reply_only_to_sender_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes });
    forall|k: int|
        0 <= k < out.len() ==> match #[trigger] out[k] {
            Output::ToRenderer { id: x, .. } => x == id || (x == s.next_id && out.contains(Output::Spawn { id: x, policy: Policy::Renderer })),
            Output::Spawn { id: x, .. } => x == s.next_id,
            Output::Kill { id: x } => x == id,
            Output::Connect { conn: x, .. } => s.next_conn <= x < s1.next_conn,
            Output::Send { .. } => false,
            Output::Close { conn: x } => exists|i: int, j: int|
                0 <= i < s.renderers.len() && 0 <= j < s.conns.len() && s.renderers[i].id == id && s.conns[j].id == x && s.conns[j].tab == s.renderers[i].tab,
            Output::Show { tab: x, .. } => exists|i: int| 0 <= i < s.renderers.len() && s.renderers[i].id == id && s.renderers[i].tab == x,
            Output::ToGpu { id: x, .. } => x == s.next_id && out.contains(Output::Spawn { id: x, policy: Policy::Gpu }),
            Output::Paint { .. } => false,
            Output::GpuStopped { .. } | Output::GpuAllSoftware | Output::NotResponding { .. } => false,
            // Item 5.19: a `FetchStyle`'s sub-fetch is the sender's.
            Output::SubConnect { renderer: x, .. } => x == id,
            Output::SubSend { renderer: x, .. } => x == id,
            Output::SubClose { renderer: x, .. } => x == id,
        }
}

// ---------------------------------------------------------------------
// What the user sees, and what a renderer is given (phase-4.md item 4.12).
// ---------------------------------------------------------------------

/// `theorem_show_only_own_tab`: a step outputs a `Show` only for a
/// `FromRenderer(id, _)` event of a live renderer `r` (it is `r`'s
/// `Display`), and then the `Show` is the step's only output, it is for
/// `r`'s tab, and the state is unchanged. No other event (a fetch, the user,
/// a timer, an exit) shows anything.
pub open spec fn show_only_own_tab_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, e);
    (exists|k: int| 0 <= k < out.len() && (#[trigger] out[k]) is Show) ==> match e {
        Event::FromRenderer { id, .. } => match find_by_id(s.renderers, id, 0) {
            Some(i) => s1 == s && out.len() == 1 && out[0] is Show && out[0]->Show_tab == s.renderers[i].tab,
            None => false,
        },
        _ => false,
    }
}

/// `theorem_address_bar_integrity`: whatever frame `bytes` renderer `id`
/// sends, every `Show` it gives is labelled with the tab and the URL the
/// kernel holds for `id`'s document, and `id` is committed, so the URL is
/// the one the kernel committed there or (item 7.16, restated) one an
/// accepted `UpdateUrl` set ([`doc_url_of`]), whose origin is the
/// renderer's lock (`theorem_url_update_same_origin`): nothing in the
/// `Display` message reaches the address line.
pub open spec fn address_bar_integrity_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let out = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes }).1;
    forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is Show ==> exists|i: int|
            0 <= i < s.renderers.len() && s.renderers[i].id == id && s.renderers[i].committed && out[k]->Show_url == doc_url_of(s.doc_urls, s.renderers[i])
                && out[k]->Show_tab == s.renderers[i].tab
}

/// The messages a renderer reads from `b`, the octets of one write: whole
/// frames, one after another, each decoding to a message (item 2.3's
/// `decode_framed`), with nothing left over. `None` if `b` is not that.
pub open spec fn decode_frames(b: Seq<u8>) -> Option<Seq<clazel_ipc::message::spec::Message>>
    decreases b.len(),
{
    if b.len() == 0 {
        Some(seq![])
    } else if b.len() < 4 {
        None
    } else {
        match clazel_ipc::frame::spec::payload_length(b.take(4)) {
            None => None,
            Some(n) => if b.len() < 4 + n {
                None
            } else {
                match clazel_ipc::message::spec::decode_framed(b.take((4 + n) as int)) {
                    None => None,
                    Some(m) => match decode_frames(b.skip((4 + n) as int)) {
                        Some(ms) => Some(seq![m] + ms),
                        None => None,
                    },
                }
            },
        }
    }
}

/// The body of `Body` messages up to a final `BodyEnd`: their bytes,
/// concatenated in order. `None` unless `ms` is zero or more `Body`, then
/// `BodyEnd`, and nothing after it.
pub open spec fn body_of(ms: Seq<clazel_ipc::message::spec::Message>) -> Option<Seq<u8>>
    decreases ms.len(),
{
    if ms.len() == 0 {
        None
    } else {
        match ms[0] {
            clazel_ipc::message::spec::Message::Body { bytes } => match body_of(ms.drop_first()) {
                Some(rest) => Some(bytes + rest),
                None => None,
            },
            clazel_ipc::message::spec::Message::BodyEnd => if ms.len() == 1 {
                Some(seq![])
            } else {
                None
            },
            _ => None,
        }
    }
}

/// What a renderer reads as a committed document from the octets `b` of one
/// write: its `Commit` and the body its `Body` frames carry, if `b` is the
/// frames of `Commit`, `Body`..., `BodyEnd`.
pub open spec fn committed_document(b: Seq<u8>) -> Option<(clazel_ipc::message::spec::Message, Seq<u8>)> {
    match decode_frames(b) {
        Some(ms) => if ms.len() > 0 && ms[0] is Commit {
            match body_of(ms.drop_first()) {
                Some(body) => Some((ms[0], body)),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `theorem_body_is_the_response`: on a `Net` event, every `ToRenderer`
/// whose octets start with a `Commit` frame is the whole document of a
/// response the tab's fetch finished with at that step (a `Done { url,
/// response }` of the transducer): the frames are exactly `Commit`, `Body`
/// frames and `BodyEnd`; the `Commit` carries the final URL (`url`
/// serialized), the response's combined `Content-Type` value and kind 0; and
/// the `Body` frames concatenate to the response's body, whole and in order.
pub open spec fn body_is_the_response_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    let out = step(rules, urls, fetch, s, Event::Net { conn, input }).1;
    forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is ToRenderer && (decode_frames(out[k]->ToRenderer_bytes) matches Some(ms) && ms.len() > 0
            && ms[0] is Commit) ==> exists|url: clazel_url::url::spec::Url, response: clazel_http::message::spec::Response|
            #![trigger response_document(response), clazel_url::url::spec::url_serializer(url, false)]
            {
                &&& net_target(s, conn) matches Some((_, _, nav)) && net_transducer_step(fetch, s, nav, input).1.contains(
                    clazel_fetch::transducer::spec::Action::Done { url, response },
                )
                &&& committed_document(out[k]->ToRenderer_bytes) == Some(
                    (
                        clazel_ipc::message::spec::Message::Commit {
                            url: clazel_encoding::utf8::spec::utf8_encode(clazel_url::url::spec::url_serializer(url, false)),
                            content_type: response_document(response).content_type,
                            kind: kind_document(),
                        },
                        response.body,
                    ),
                )
            }
}

/// Some output of `out` is a `ToRenderer` to `id` whose octets are exactly
/// [`commit_frames`] of `url` and some document: the one write that commits
/// a document at `url` in renderer `id`.
pub open spec fn commit_sent(out: Seq<Output>, id: nat, url: Seq<u32>) -> bool {
    exists|k: int, doc: Document|
        #![trigger out[k], commit_frames(url, doc)]
        0 <= k < out.len() && out[k] == Output::ToRenderer { id, bytes: commit_frames(url, doc) }
}

/// `theorem_committed_only_after_commit` (item 4.12): over every run from the
/// kernel's first state, a renderer the kernel holds as committed was sent a
/// `Commit` (the write of `Commit`, `Body`... and `BodyEnd` that
/// [`commit_frames`] gives) at the URL the kernel holds for it, earlier in
/// the run. So the flag that lets a renderer `Display`
/// ([`accepted_message`]) and the URL a `Show` is labelled with
/// (`theorem_address_bar_integrity`) both come from a commit the kernel
/// sent, never from the renderer. Renderer ids are never reused
/// (`next_id`), so the write went to this renderer.
pub open spec fn committed_only_after_commit_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, t: Seq<Event>) -> bool {
    let s = run_state(rules, urls, fetch, init_state(), t);
    let out = run_outputs(rules, urls, fetch, init_state(), t);
    forall|i: int| 0 <= i < s.renderers.len() && (#[trigger] s.renderers[i]).committed ==> commit_sent(out, s.renderers[i].id, s.renderers[i].url)
}

/// `theorem_net_only_to_tab` (item 3.7; replaces `theorem_fetched_only_to_tab`):
/// a `Net { conn, _ }` event is attributed to the renderer of its connection's
/// tab, as a frame is to its socket's: its renderer-bound outputs are
/// `ToRenderer`s for that renderer or for the renderer spawned in that step (id
/// `next_id`, with a `Spawn` among the outputs), a `Spawn` for `next_id`, and a
/// `Kill` of that renderer. (Its `Connect`, `Send` and `Close` outputs concern
/// only that tab's connections: `connection_ownership_statement`.) Item 5.18:
/// a `ToGpu` is for the GPU process of the renderer spawned in that step, and
/// a `Net` event never gives a `Paint`.
pub open spec fn net_only_to_tab_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    let out = step(rules, urls, fetch, s, Event::Net { conn, input }).1;
    match net_target(s, conn) {
        None => true,
        Some((c, _, _)) => forall|k: int|
            0 <= k < out.len() ==> match #[trigger] out[k] {
                Output::ToRenderer { id: x, .. } => (exists|i: int| 0 <= i < s.renderers.len() && s.renderers[i].tab == c.tab && s.renderers[i].id == x) || (x == s.next_id && out.contains(
                    Output::Spawn { id: x, policy: Policy::Renderer },
                )),
                Output::Spawn { id: x, .. } => x == s.next_id,
                Output::Kill { id: x } => exists|i: int| 0 <= i < s.renderers.len() && s.renderers[i].tab == c.tab && s.renderers[i].id == x,
                Output::Connect { .. } => true,
                Output::Send { .. } => true,
                Output::Close { .. } => true,
                Output::Show { .. } => false,
                Output::ToGpu { id: x, .. } => x == s.next_id && out.contains(Output::Spawn { id: x, policy: Policy::Gpu }),
                Output::Paint { .. } => false,
                Output::GpuStopped { .. } | Output::GpuAllSoftware | Output::NotResponding { .. } => false,
                Output::SubConnect { .. } | Output::SubSend { .. } | Output::SubClose { .. } => false,
            },
    }
}

/// `theorem_net_answers_connection` (item 3.7; replaces
/// `theorem_fetched_answers_navigation`): a `Net { conn, _ }` event does
/// nothing (no state change, no output) unless it is about an open connection
/// ([`net_target`]: the connection is in the table, its tab is open and its
/// renderer is navigating); and a step that leaves a tab's renderer no longer
/// navigating leaves the tab no connection, so a late event of a finished
/// fetch is ignored. And a step on which the transducer ends the fetch
/// (`Done` or `Fail` among its actions) leaves the tab's renderer not
/// navigating and the tab without connections, whether the navigation
/// committed or failed (`commit_navigation`, `abort_navigation`).
pub open spec fn net_answers_connection_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::Net { conn, input });
    &&& (net_target(s, conn) is None ==> s1 == s && out == Seq::<Output>::empty())
    &&& (net_target(s, conn) matches Some((c, _, _)) ==> forall|j: int, k: int|
        0 <= j < s1.renderers.len() && 0 <= k < s1.conns.len() && (#[trigger] s1.renderers[j]).tab == c.tab && (#[trigger] s1.conns[k]).tab == c.tab
            ==> s1.renderers[j].pending is Some)
    &&& (net_target(s, conn) matches Some((c, _, nav)) ==> {
        let actions = net_transducer_step(fetch, s, nav, input).1;
        (exists|a: int|
            0 <= a < actions.len() && ((#[trigger] actions[a]) is Done || actions[a] is Fail)) ==> {
            &&& forall|j: int| 0 <= j < s1.renderers.len() && (#[trigger] s1.renderers[j]).tab == c.tab ==> s1.renderers[j].pending is None
            &&& forall|k: int| 0 <= k < s1.conns.len() ==> (#[trigger] s1.conns[k]).tab != c.tab
        }
    })
}

/// `theorem_wire_cookies`, kernel level (item 3.7): every `Send` the kernel
/// outputs for a `Net` event is on the event's connection and is a `Send`
/// action of that connection's fetch's transducer at that step (nothing on
/// the wire is made anywhere else); so, by item 3.6's `theorem_wire_cookies`,
/// it is a valid request for the fetch's current URL whose only part derived
/// from the jar is its `Cookie` field, and that field is RFC 6265bis §5.8.3's
/// cookie-string for that request, from the kernel's jar at the step, at
/// its time, for the request's context (or no field, if no valid request can
/// carry that string).
///
/// The transducer reads the jar with its own Public Suffix List
/// (`fetch.urls.rules`), the kernel applies the jar operations with `rules`;
/// the statement is about a transducer whose list is the kernel's
/// (`fetch.urls.rules == rules`), which the shipped instantiation satisfies
/// (`real_theorems::corollary_real_wire_cookies`, and the exec kernel's
/// `fetch.urls.rules == psl()` precondition).
pub open spec fn wire_cookies_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    let out = step(rules, urls, fetch, s, Event::Net { conn, input }).1;
    fetch.urls.rules == rules ==> match net_target(s, conn) {
        None => true,
        Some((c, _, nav)) => {
            let actions = net_transducer_step(fetch, s, nav, input).1;
            forall|k: int|
                0 <= k < out.len() ==> match #[trigger] out[k] {
                    Output::Send { conn: x, bytes } => x == conn && (exists|a: int| 0 <= a < actions.len() && actions[a] == clazel_fetch::transducer::spec::Action::Send(bytes))
                        && clazel_fetch::transducer::contract::is_wire_request(
                        nav.fetch.url,
                        nav.fetch.req,
                        clazel_fetch::transducer::contract::carried(
                            nav.fetch.url,
                            nav.fetch.req,
                            clazel_cookie::storage::spec::retrieve_cookie_string(
                                rules,
                                s.jar,
                                (fetch.urls.request_url)(nav.fetch.url),
                                clazel_fetch::transducer::spec::request_context(fetch.urls, nav.fetch),
                                s.now,
                            ),
                        ),
                        bytes,
                    ),
                    _ => true,
                }
        },
    }
}

/// `theorem_net_jar_frame` (item 3.7): a `Net` event changes the jar only by
/// its fetch's jar operations: the jar after it is the jar before with the
/// operations of the transducer's step applied in order ([`apply_net_ops`]:
/// retrieval, and §5.7 storage behind [`store_allowed`]); and, by item 3.6's
/// `theorem_jar_frame` and `theorem_ops_name_request`, those operations are
/// the retrieval for the request the step builds and the storage of the
/// final response's own `Set-Cookie` lines, each naming only the fetch's
/// current request and the step's time. An event that is not about an open
/// connection leaves the jar as it is.
pub open spec fn net_jar_frame_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    let s1 = step(rules, urls, fetch, s, Event::Net { conn, input }).0;
    match net_target(s, conn) {
        None => s1.jar == s.jar,
        Some((c, _, nav)) => {
            let ops = net_transducer_step(fetch, s, nav, input).2;
            &&& s1.jar == apply_net_ops(rules, s.jar, ops)
            &&& clazel_fetch::transducer::contract::jar_frame(fetch.http, fetch.urls, nav.fetch, input, s.jar, s.now)
            &&& clazel_fetch::transducer::contract::ops_name_request(fetch.urls, nav.fetch, s.now, ops)
        },
    }
}

/// The tab an event is about, for connections: the sender's tab for a
/// `FromRenderer` of a renderer that exists (item 7.16: the tab a popup opens,
/// for its accepted `OpenTab`), the tab of a `NavigateTab`, the
/// tab an `OpenTab` without a script opens (whose fetch it starts, item
/// 4.12), the tab of the renderer that exits, the owner of the
/// connection of a `Net` (when it is open), and (item 5.18) the tab of the
/// renderer whose GPU process sent a frame (which may close the tab). Other
/// events are about no tab.
pub open spec fn event_tab(s: State, e: Event) -> Option<nat> {
    match e {
        Event::FromRenderer { id, bytes } => match find_by_id(s.renderers, id, 0) {
            // Item 7.16: a popup's fetch is the new tab's, as an `OpenTab`'s.
            Some(i) => if accepted_message(s.renderers[i], bytes) matches Some(clazel_ipc::message::spec::Message::OpenTab { .. }) {
                Some(s.next_id)
            } else {
                Some(s.renderers[i].tab)
            },
            None => None,
        },
        Event::NavigateTab { tab, .. } => Some(tab),
        Event::SubmitTab { tab, .. } => Some(tab),
        Event::OpenTab { script, .. } => if script is None {
            Some(s.next_id)
        } else {
            None
        },
        Event::RendererExited { id } => match find_by_id(s.renderers, id, 0) {
            Some(i) => Some(s.renderers[i].tab),
            None => None,
        },
        Event::Net { conn, .. } => match net_target(s, conn) {
            Some((c, _, _)) => Some(c.tab),
            None => None,
        },
        Event::FromGpu { id, .. } => match find_by_id(s.renderers, id, 0) {
            Some(i) => Some(s.renderers[i].tab),
            None => None,
        },
        _ => None,
    }
}

/// `theorem_connection_ownership` (item 3.7): connections belong to the tab
/// whose fetch opened them, and an event concerns only its own tab's. For
/// every event, with `t` the tab it is about ([`event_tab`]):
///
/// - an event about no tab changes no connection and gives no `Connect`,
///   `Send` or `Close`;
/// - the connections of every other tab are still there, unchanged;
/// - a connection that is new (an id from `next_conn` on) belongs to `t`
///   and carries the partition key of `t`'s renderer's domain;
/// - a connection the old connections keep, they keep unchanged;
/// - every `Send` and `Close` names a connection of `t` in the old table or a
///   connection of this step; every `Connect` names a connection of this step
///   (which is `t`'s if it is still open);
/// - connection ids are allocated in order, never reused: the counter does
///   not go down, and a connection of the new table below the old counter is
///   in the old table.
pub open spec fn connection_ownership_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, e);
    &&& s.next_conn <= s1.next_conn
    &&& forall|j: int| 0 <= j < s1.conns.len() && (#[trigger] s1.conns[j]).id < s.next_conn ==> s.conns.contains(s1.conns[j])
    &&& (event_tab(s, e) is None ==> s1.conns == s.conns && s1.next_conn == s.next_conn && forall|k: int|
        0 <= k < out.len() ==> !((#[trigger] out[k]) is Connect || out[k] is Send || out[k] is Close))
    &&& (event_tab(s, e) matches Some(t) ==> {
        &&& forall|j: int| 0 <= j < s.conns.len() && (#[trigger] s.conns[j]).tab != t ==> s1.conns.contains(s.conns[j])
        &&& forall|j: int|
            0 <= j < s1.conns.len() && (#[trigger] s1.conns[j]).id >= s.next_conn ==> s1.conns[j].tab == t && exists|i: int|
                0 <= i < s1.renderers.len() && s1.renderers[i].tab == t && (s1.renderers[i].pending matches Some(nav) && nav.partition == s1.conns[j].partition)
        &&& forall|k: int|
            0 <= k < out.len() ==> match #[trigger] out[k] {
                Output::Connect { conn: x, .. } => s.next_conn <= x < s1.next_conn,
                Output::Send { conn: x, .. } => (exists|j: int| 0 <= j < s.conns.len() && s.conns[j].id == x && s.conns[j].tab == t) || (s.next_conn <= x < s1.next_conn),
                Output::Close { conn: x } => (exists|j: int| 0 <= j < s.conns.len() && s.conns[j].id == x && s.conns[j].tab == t) || (s.next_conn <= x < s1.next_conn),
                _ => true,
            }
    })
}

/// The event is handled by the kernel's own parsing of a URL: `OpenTab`,
/// `NavigateTab`, a renderer's frame that decodes to a `Navigate`, or the
/// `Net` event that commits a navigation (or ends it, or steps it: it
/// changes the renderer's `pending`).
pub open spec fn navigation_event(e: Event) -> bool {
    match e {
        Event::OpenTab { .. } => true,
        Event::NavigateTab { .. } => true,
        Event::SubmitTab { .. } => true,
        Event::Net { .. } => true,
        Event::FromRenderer { bytes, .. } => decode_renderer_frame(bytes) matches Some(clazel_ipc::message::spec::Message::Navigate { .. })
            || decode_renderer_frame(bytes) matches Some(clazel_ipc::message::spec::Message::Submit { .. })
            // Item 7.16: a popup adds a renderer (a new tab).
            || decode_renderer_frame(bytes) matches Some(clazel_ipc::message::spec::Message::OpenTab { .. }),
        _ => false,
    }
}

/// `theorem_lock_is_committed_origin`, part 1 (a state): every renderer's
/// lock is the origin of its committed URL: `lock_of_url`, i.e. a tuple
/// origin itself, or `Opaque(renderer id)` for an opaque one.
pub open spec fn lock_is_committed_origin_statement(urls: UrlFns, s: State) -> bool {
    forall|i: int|
        0 <= i < s.renderers.len() ==> (lock_of_url(urls, (#[trigger] s.renderers[i]).url, s.renderers[i].id) == Some(s.renderers[i].lock)
            && match (urls.origin_of)(s.renderers[i].url) {
            Some(o) => match o {
                clazel_origin::spec::Origin::Tuple { .. } => s.renderers[i].lock == o,
                clazel_origin::spec::Origin::Opaque(_) => s.renderers[i].lock == clazel_origin::spec::Origin::Opaque(s.renderers[i].id),
            },
            None => false,
        })
}

/// `theorem_lock_is_committed_origin`, part 2 (a step): a renderer's lock
/// never changes while its id lives, and an event that is not a navigation
/// event creates no renderer (every renderer after the step was there
/// before, unchanged). A `Net` event that ends a fetch is a navigation
/// event: the lock its commit gives is `lock_of_url` of the final URL, the
/// kernel's to lock.
pub open spec fn lock_set_only_by_navigation_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let s1 = step(rules, urls, fetch, s, e).0;
    &&& forall|i: int, j: int|
        0 <= i < s.renderers.len() && 0 <= j < s1.renderers.len() && (#[trigger] s.renderers[i]).id == (#[trigger] s1.renderers[j]).id
            ==> s.renderers[i].lock == s1.renderers[j].lock
    &&& (!navigation_event(e) ==> forall|j: int| 0 <= j < s1.renderers.len() ==> s.renderers.contains(#[trigger] s1.renderers[j]))
}

/// The cookie string of HTML's `document.cookie` getter for a document with
/// lock `lock` and committed URL `url`: "if the document is a cookie-averse
/// Document object, then return the empty string; otherwise the cookie-string
/// for the document's URL for a non-HTTP API". The document's URL is its
/// lock's scheme and host and the committed URL's path.
pub open spec fn html_cookie_getter(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    jar: Seq<clazel_cookie::storage::spec::Cookie>,
    now: int,
    lock: clazel_origin::spec::Origin,
    url: Seq<u32>,
) -> Seq<u8> {
    if cookie_averse(rules, lock) {
        seq![]
    } else {
        clazel_cookie::storage::spec::retrieve_cookie_string(
            rules,
            jar,
            clazel_cookie::storage::spec::RequestUrl {
                scheme: clazel_cookie::matching::spec::narrow(lock_scheme(lock)),
                host: lock_host(lock),
                path: (urls.path_of)(url),
            },
            document_context(lock),
            now,
        )
    }
}

/// `theorem_cookie_confidentiality`: if renderer `id` sends `CookieGet`, the
/// kernel's only output is a `CookieValue` to it holding exactly the getter's
/// string over the jar at that moment, and every cookie in it is not
/// HttpOnly, is one the lock's host and the committed path get
/// (`cookie_is_retrieved`), and is in the live jar.
pub open spec fn cookie_confidentiality_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    match find_by_id(s.renderers, id, 0) {
        None => true,
        Some(i) => {
            let r = s.renderers[i];
            decode_renderer_frame(bytes) matches Some(clazel_ipc::message::spec::Message::CookieGet) ==> {
                &&& step(rules, urls, fetch, s, Event::FromRenderer { id, bytes }).1 == reply(
                    r,
                    clazel_ipc::message::spec::Message::CookieValue { cookie_string: html_cookie_getter(rules, urls, s.jar, s.now, r.lock, r.url) },
                )
                &&& (!cookie_averse(rules, r.lock) ==> {
                    let list = clazel_cookie::storage::spec::retrieval_cookie_list(
                        rules,
                        clazel_cookie::storage::spec::evict_expired(s.jar, s.now),
                        request_url_of(urls, r),
                        document_context(r.lock),
                    );
                    forall|k: int|
                        0 <= k < list.len() ==> (!(#[trigger] list[k]).http_only_flag && lock_host(r.lock) is Some
                            && clazel_cookie::storage::spec::cookie_is_retrieved(
                            rules,
                            request_url_of(urls, r),
                            document_context(r.lock),
                            lock_host(r.lock)->Some_0,
                            list[k],
                        ) && clazel_cookie::storage::spec::evict_expired(s.jar, s.now).contains(list[k]))
                })
            }
        },
    }
}

/// `theorem_cookie_integrity`: after an event the jar is: for a
/// `FromRenderer(id, bytes)` of a renderer found whose frame is `CookieSet`,
/// 6265bis storage applied to its string; for `CookieGet`, the retrieval's
/// own update (§5.8.3 step 5); both with the sender's request URL and the
/// non-HTTP API flag (and unchanged for a cookie-averse lock); for `Tick`,
/// the old jar after the eviction of expired cookies; for a `Net` about an
/// open connection ([`net_target`]), the jar after the jar operations of the
/// transducer's step ([`apply_net_ops`]: §5.8.3 retrieval for the request it
/// builds and §5.7 storage of the final response's `Set-Cookie` lines, each
/// with the request it answers, never for a public suffix); item 5.19: for a
/// `SubNet` about the current connection of a live sub-fetch whose request
/// carries credentials, the jar after the jar operations of that sub-fetch's
/// transducer step (on a cross-origin request, unchanged); for anything else,
/// unchanged.
pub open spec fn cookie_integrity_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let s1 = step(rules, urls, fetch, s, e).0;
    match e {
        Event::FromRenderer { id, bytes } => match find_by_id(s.renderers, id, 0) {
            None => s1.jar == s.jar,
            Some(i) => {
                let r = s.renderers[i];
                match decode_renderer_frame(bytes) {
                    Some(clazel_ipc::message::spec::Message::CookieSet { cookie_string }) => if cookie_averse(rules, r.lock) {
                        s1.jar == s.jar
                    } else {
                        s1.jar == clazel_cookie::storage::spec::store_a_set_cookie_string(
                            rules,
                            s.jar,
                            cookie_string,
                            request_url_of(urls, r),
                            document_context(r.lock),
                            s.now,
                        )
                    },
                    Some(clazel_ipc::message::spec::Message::CookieGet) => if cookie_averse(rules, r.lock) {
                        s1.jar == s.jar
                    } else {
                        s1.jar == clazel_cookie::storage::spec::jar_after_retrieval(rules, s.jar, request_url_of(urls, r), document_context(r.lock), s.now)
                    },
                    _ => s1.jar == s.jar,
                }
            },
        },
        Event::Tick { time } => s1.jar == clazel_cookie::storage::spec::evict_expired(s.jar, if time > s.now { time } else { s.now }),
        Event::Net { conn, input } => match net_target(s, conn) {
            Some((_, _, nav)) => s1.jar == apply_net_ops(rules, s.jar, net_transducer_step(fetch, s, nav, input).2),
            None => s1.jar == s.jar,
        },
        Event::SubNet { renderer, serial, hop, input } => match subnet_target(s, renderer, serial) {
            Some(f) => {
                if subfetch_live(s, f) && hop != 0 && f.hop == hop && credentialed(fetch, f.lock, f.fetch.url) {
                    s1.jar == apply_net_ops(
                        rules,
                        s.jar,
                        clazel_fetch::transducer::spec::step(fetch.http, fetch.urls, f.fetch, input, s.jar, s.now).2,
                    )
                } else {
                    s1.jar == s.jar
                }
            },
            None => s1.jar == s.jar,
        },
        _ => s1.jar == s.jar,
    }
}

/// A `localStorage` call.
pub open spec fn is_storage_message(m: clazel_ipc::message::spec::Message) -> bool {
    m is StorageGetItem || m is StorageSetItem || m is StorageRemoveItem || m is StorageClear || m is StorageKey || m is StorageLength
}

/// `theorem_storage_same_origin`: a storage request of renderer `id` (of a
/// tuple lock) changes only the map of its lock, nothing else of the state,
/// and its outputs and the new map of its lock are a function of the old map
/// of its lock alone: another state whose renderer `id` has the same lock
/// and whose map for that lock is the same gives the same outputs and the
/// same map.
pub open spec fn storage_same_origin_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, s2: State, id: nat, bytes: Seq<u8>) -> bool {
    match (find_by_id(s.renderers, id, 0), find_by_id(s2.renderers, id, 0)) {
        (Some(i), Some(i2)) => {
            let r = s.renderers[i];
            (decode_renderer_frame(bytes) matches Some(m) && is_storage_message(m) && r.lock is Tuple) ==> {
                let out = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes });
                &&& forall|o: clazel_origin::spec::Origin| o != r.lock ==> storage_of(out.0, o) == storage_of(s, o)
                &&& out.0.renderers == s.renderers && out.0.jar == s.jar && out.0.next_id == s.next_id && out.0.now == s.now
                &&& (s2.renderers[i2].lock == r.lock && storage_of(s2, r.lock) == storage_of(s, r.lock) ==> step(rules, urls, fetch, s2, Event::FromRenderer { id, bytes }).1
                    == out.1 && storage_of(step(rules, urls, fetch, s2, Event::FromRenderer { id, bytes }).0, r.lock) == storage_of(out.0, r.lock))
            }
        },
        _ => true,
    }
}

// ---------------------------------------------------------------------
// Surfaces, viewports and input (phase-5.md item 5.18).
// ---------------------------------------------------------------------

/// `theorem_paint_only_own_tab`: a step outputs a `Paint` only for a
/// `FromGpu(id, _)` event of a live renderer `r` (it is a `FrameReady` of
/// `r`'s GPU process), and then the `Paint` is the step's only output, it is
/// for `r`'s tab, and the state is unchanged. No other event (a renderer's
/// frame, a fetch, the user, a timer, an exit) paints. And whatever frame
/// the GPU process of `id` sends, its outputs are only that `Paint`, or the
/// `Kill` of `id` with the `Close`s of its own tab's connections: a GPU
/// process can affect no other tab.
pub open spec fn paint_only_own_tab_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, e);
    &&& ((exists|k: int| 0 <= k < out.len() && (#[trigger] out[k]) is Paint) ==> match e {
        Event::FromGpu { id, .. } => match find_by_id(s.renderers, id, 0) {
            Some(i) => s1 == s && out.len() == 1 && out[0] is Paint && out[0]->Paint_tab == s.renderers[i].tab,
            None => false,
        },
        _ => false,
    })
    &&& (e matches Event::FromGpu { id, .. } ==> forall|k: int|
        0 <= k < out.len() ==> match #[trigger] out[k] {
            Output::Paint { tab: x, .. } => exists|i: int| 0 <= i < s.renderers.len() && s.renderers[i].id == id && s.renderers[i].tab == x,
            Output::Kill { id: x } => x == id,
            Output::Close { conn: x } => exists|i: int, j: int|
                0 <= i < s.renderers.len() && 0 <= j < s.conns.len() && s.renderers[i].id == id && s.conns[j].id == x && s.conns[j].tab == s.renderers[i].tab,
            _ => false,
        })
}

/// `theorem_address_bar_integrity`, restated for item 5.18 (the second
/// half; the first is [`address_bar_integrity_statement`], for `Show`):
/// whatever frame `bytes` the GPU process of renderer `id` sends, every
/// `Paint` it gives is labelled with the tab, the URL and the title the
/// kernel holds for `id` (the URL its document's, item 7.16, as for `Show`),
/// and `id` is committed, so the URL is the one the kernel committed there
/// or one an accepted `UpdateUrl` set: nothing in the message reaches the
/// address bar.
/// The frame's sender is the GPU process paired with `id`, whose lock is the
/// document's origin. With [`paint_only_own_tab_statement`] (no other event
/// paints), this covers every message content from either process.
pub open spec fn paint_address_bar_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let out = step(rules, urls, fetch, s, Event::FromGpu { id, bytes }).1;
    forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is Paint ==> exists|i: int|
            0 <= i < s.renderers.len() && s.renderers[i].id == id && s.renderers[i].committed && out[k]->Paint_url == doc_url_of(s.doc_urls, s.renderers[i])
                && out[k]->Paint_tab == s.renderers[i].tab && out[k]->Paint_title == title_of(s.titles, s.renderers[i])
}

/// `theorem_paint_fits_viewport`: every `Paint` of every step is at most the
/// viewport the kernel holds for its tab in both dimensions, and names a
/// buffer of the ring.
pub open spec fn paint_fits_viewport_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let out = step(rules, urls, fetch, s, e).1;
    forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is Paint ==> {
            &&& out[k]->Paint_width <= viewport_of(s, out[k]->Paint_tab).width
            &&& out[k]->Paint_height <= viewport_of(s, out[k]->Paint_tab).height
            &&& out[k]->Paint_buffer < ring_size()
        }
}

/// `theorem_channel_only_own_tab`: in every step, a process is started only
/// as one of a pair, a GPU process and the renderer of the same id, both
/// started in that step and with the step's fresh id (`next_id`): the host's
/// socket pair for the renderer's lists joins exactly those two. And a frame
/// for a GPU process goes only to the pair the step started, or, on the
/// host's `Resize` of a tab, to the GPU process of that tab's renderer. A
/// renderer's id and tab never change while it lives, ids are never reused,
/// and a tab has one renderer (`renderers_wf`), so the pair belongs to one
/// tab from its start to its `Kill`: no list can reach another tab's GPU
/// process.
///
/// (Restated before its proof from the first statement of this commit
/// series, which also said the pair's renderer is, after the step, its tab's
/// current renderer. That half follows from the fresh id and `renderers_wf`
/// but needs a frame lemma through every navigation path, and is not part of
/// what this theorem states now; see the crate README.)
///
/// Item 5.17c adds the restart: on the host's `GpuExited` of renderer `x`'s
/// GPU process, a new GPU process for `x` alone (no renderer is started, and
/// `x` names a live renderer), and its `GpuViewport`.
pub open spec fn channel_only_own_tab_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let out = step(rules, urls, fetch, s, e).1;
    forall|k: int|
        0 <= k < out.len() ==> match #[trigger] out[k] {
            Output::Spawn { id: x, policy: p } => (x == s.next_id && out.contains(Output::Spawn { id: x, policy: Policy::Gpu }) && out.contains(
                Output::Spawn { id: x, policy: Policy::Renderer },
            )) || (gpu_restarted(s, e, x) && p != Policy::Renderer),
            Output::ToGpu { id: x, .. } => (x == s.next_id && out.contains(Output::Spawn { id: x, policy: Policy::Gpu })) || (e matches Event::Resize {
                tab,
                ..
            } && find_by_tab(s.renderers, tab, 0) matches Some(i) && s.renderers[i].id == x) || gpu_restarted(s, e, x),
            _ => true,
        }
}

/// The event is the host's `GpuExited` of the GPU process of live renderer
/// `x` (item 5.17c).
pub open spec fn gpu_restarted(s: State, e: Event, x: nat) -> bool {
    e == Event::GpuExited { id: x } && find_by_id(s.renderers, x, 0) is Some
}

/// `theorem_input_only_to_own_tab`: the user's input on `tab` changes no
/// state but (item 7.16, restated) the transient user activation of the
/// tab's renderer, which a click or a key to a committed one sets to the
/// window ([`set_activation`]), and gives exactly one output, the `Input`
/// frame to `tab`'s renderer, or none if the tab has no renderer.
pub open spec fn input_only_to_own_tab_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, tab: nat, input: UserInput) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::Input { tab, input });
    &&& match find_by_tab(s.renderers, tab, 0) {
        None => s1 == s && out == Seq::<Output>::empty(),
        Some(i) => {
            &&& s1 == (if s.renderers[i].committed && is_activating_input(input) {
                State { acts: set_activation(s.acts, s.renderers[i].id, s.renderers[i].lock, activation_window()), ..s }
            } else {
                s
            })
            &&& out == seq![Output::ToRenderer { id: s.renderers[i].id, bytes: input_frame(input) }]
        },
    }
}

/// `theorem_viewport_only_to_own_tab` (item 5.18; not named in the item, a
/// companion of the input theorem): the host's `Resize` of `tab` changes only
/// the viewport the kernel holds for `tab`, which becomes the one given, and
/// tells only `tab`'s renderer (`Viewport`) and its GPU process
/// (`GpuViewport`), or nobody if the tab has no renderer.
pub open spec fn viewport_only_to_own_tab_statement(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    tab: nat,
    width: u64,
    height: u64,
    scale: u64,
) -> bool {
    let v = Viewport { width, height, scale };
    let (s1, out) = step(rules, urls, fetch, s, Event::Resize { tab, width, height, scale });
    &&& s1 == State { viewports: s1.viewports, ..s }
    &&& viewport_of(s1, tab) == v
    &&& forall|t: nat| t != tab ==> viewport_of(s1, t) == viewport_of(s, t)
    &&& match find_by_tab(s.renderers, tab, 0) {
        None => out == Seq::<Output>::empty(),
        Some(i) => out == seq![
            Output::ToRenderer { id: s.renderers[i].id, bytes: viewport_frame(v) },
            Output::ToGpu { id: s.renderers[i].id, bytes: gpu_viewport_frame(v) },
        ],
    }
}

// ---------------------------------------------------------------------
// Style sheet fetches (phase-5.md item 5.19).
// ---------------------------------------------------------------------

/// `theorem_subfetch_only_to_requester` (restated for item 7.16: a script
/// fetch's frames are `Script*`, a sheet fetch's `Style*`, by the sub-fetch's
/// `script` flag): every frame of a sub-fetch's answer
/// goes to the renderer that asked, under its own request id, and only while
/// the sub-fetch belongs to that renderer's current document (it is live:
/// the renderer is live, committed and has the lock it asked with, and no
/// commit has replaced the document since). A `SubNet` event sends frames
/// only to its sub-fetch's renderer: the sheet (`StyleResponse`, the body,
/// `StyleEnd`) or `StyleFailed`, each under the sub-fetch's request id. A
/// `Tick` sends only `StyleFailed`, each to the renderer of a sub-fetch that
/// is live at the tick. (A `FetchStyle`'s refusal goes to its sender:
/// `theorem_reply_only_to_sender`.)
/// The frames sub-fetch `f` may be answered with: its failure frame
/// ([`failed_frame_of`]), or, for a style sheet or script fetch, its kind's
/// frames of some document, and, for a `Fetch` (item 7.16), an opaque
/// response or the `Fetch*` frames of some response.
pub open spec fn sub_answer(f: SubFetch, bytes: Seq<u8>) -> bool {
    bytes == failed_frame_of(f) || match f.api {
        None => exists|doc: Document| bytes == #[trigger] sub_frames(f.script, f.request, doc),
        Some(_) => bytes == fetch_opaque_frames(f.request) || exists|response: clazel_http::message::spec::Response|
            bytes == #[trigger] fetch_frames(f.request, response),
    }
}

pub open spec fn subfetch_only_to_requester_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let out = step(rules, urls, fetch, s, e).1;
    forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is ToRenderer ==> match e {
            Event::SubNet { renderer, serial, .. } => match subnet_target(s, renderer, serial) {
                Some(f) => {
                    &&& out[k]->ToRenderer_id == renderer
                    &&& subfetch_live(s, f)
                    &&& sub_answer(f, out[k]->ToRenderer_bytes)
                },
                None => false,
            },
            Event::Tick { time } => exists|j: int|
                0 <= j < s.subfetches.len() && s.subfetches[j].renderer == out[k]->ToRenderer_id && subfetch_live(tick(s, time).0, s.subfetches[j])
                    && out[k]->ToRenderer_bytes == failed_frame_of(s.subfetches[j]),
            _ => true,
        }
}

/// `theorem_subfetch_credentials` (5.0(h)): only a `SubNet` event writes to a
/// sub-fetch connection, only to the connection it reports on, and every
/// octet it writes is a valid request for the sub-fetch's current URL whose
/// only part derived from a jar is its `Cookie` field: item 3.6's
/// `theorem_wire_cookies`, with the jar the step was given, which is the
/// kernel's jar when the URL is same-origin with the renderer's lock
/// ([`credentialed`]) and an empty jar when it is not. So a cross-origin
/// request carries nothing derived from the kernel's jar.
pub open spec fn subfetch_credentials_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let out = step(rules, urls, fetch, s, e).1;
    fetch.urls.rules == rules ==> forall|k: int|
        0 <= k < out.len() && (#[trigger] out[k]) is SubSend ==> match e {
            Event::SubNet { renderer, serial, hop, input } => match subnet_target(s, renderer, serial) {
                Some(f) => {
                    let jar = if credentialed(fetch, f.lock, f.fetch.url) { s.jar } else { Seq::<clazel_cookie::storage::spec::Cookie>::empty() };
                    &&& out[k]->SubSend_renderer == renderer && out[k]->SubSend_serial == serial && out[k]->SubSend_hop == hop
                    &&& clazel_fetch::transducer::contract::is_wire_request(
                        f.fetch.url,
                        f.fetch.req,
                        clazel_fetch::transducer::contract::carried(
                            f.fetch.url,
                            f.fetch.req,
                            clazel_cookie::storage::spec::retrieve_cookie_string(
                                rules,
                                jar,
                                (fetch.urls.request_url)(f.fetch.url),
                                clazel_fetch::transducer::spec::request_context(fetch.urls, f.fetch),
                                s.now,
                            ),
                        ),
                        out[k]->SubSend_bytes,
                    )
                },
                None => false,
            },
            _ => false,
        }
}

/// `theorem_connection_ownership`, restated for item 5.19 (the second half;
/// the first is [`connection_ownership_statement`], for navigations): a
/// sub-fetch's connections are its renderer's tab's. Every sub-fetch
/// connection output names a sub-fetch of the event's own renderer (the
/// sender of a `FetchStyle`, or the sub-fetch a `SubNet` reports on) or, on a
/// `Tick`, a sub-fetch of the old table; no other event names one. A
/// sub-fetch the step creates is the sender's, on the sender's tab, with the
/// sender's domain as its partition key; and a sub-fetch that stays keeps its
/// renderer, lock, tab and partition key.
pub open spec fn subfetch_ownership_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, e);
    &&& forall|k: int|
        0 <= k < out.len() && ((#[trigger] out[k]) is SubConnect || out[k] is SubSend || out[k] is SubClose) ==> match e {
            Event::FromRenderer { id, .. } => crate::domain::output_id(out[k]) == id,
            Event::SubNet { renderer, .. } => crate::domain::output_id(out[k]) == renderer,
            Event::Tick { .. } => exists|j: int| 0 <= j < s.subfetches.len() && s.subfetches[j].renderer == crate::domain::output_id(out[k]),
            _ => false,
        }
    &&& forall|j: int|
        0 <= j < s1.subfetches.len() ==> match subfetch_of(
            s.subfetches,
            (#[trigger] s1.subfetches[j]).renderer,
            s1.subfetches[j].lock,
            s1.subfetches[j].serial,
        ) {
            Some(f) => s1.subfetches[j].tab == f.tab && s1.subfetches[j].partition == f.partition,
            None => e matches Event::FromRenderer { id, .. } && s1.subfetches[j].renderer == id && exists|i: int|
                0 <= i < s.renderers.len() && s.renderers[i].id == id && s1.subfetches[j].lock == s.renderers[i].lock && s1.subfetches[j].tab
                    == s.renderers[i].tab && s1.subfetches[j].partition == crate::domain::domain_of_renderer(rules, s.renderers[i]),
        }
}

/// The limits of item 5.19, as a theorem (`theorem_subfetch_limits`): a step
/// never takes a renderer's sub-fetches in flight past
/// [`max_subfetches_at_once`] or its document's count past
/// [`max_subfetches_per_document`], when they were within them before.
pub open spec fn subfetch_limits_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event, id: nat, lock: clazel_origin::spec::Origin) -> bool {
    let s1 = step(rules, urls, fetch, s, e).0;
    &&& (live_subfetches(s.subfetches, id, lock) <= max_subfetches_at_once() ==> live_subfetches(s1.subfetches, id, lock) <= max_subfetches_at_once())
    &&& (subcount_of(s.subcounts, id, lock).1 <= max_subfetches_per_document() ==> subcount_of(s1.subcounts, id, lock).1 <= max_subfetches_per_document())
}

/// `theorem_commit_ends_subfetches` (item 5.19, "a navigation ends the old
/// document's sub-fetches"): a commit that keeps the tab's renderer (a
/// same-origin navigation) leaves none of its sub-fetches live, and a commit
/// that replaces it leaves the old renderer not live, so none of its
/// sub-fetches is either.
pub open spec fn commit_ends_subfetches_statement(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, doc: Document) -> bool {
    let s1 = navigate_tab(urls, s, tab, url, doc).0;
    match find_by_tab(s.renderers, tab, 0) {
        Some(i) => forall|j: int|
            0 <= j < s1.subfetches.len() && (#[trigger] s1.subfetches[j]).renderer == s.renderers[i].id && s1.subfetches[j].lock == s.renderers[i].lock
                && s1 != s ==> !subfetch_live(s1, s1.subfetches[j]),
        None => true,
    }
}

// ---------------------------------------------------------------------
// Script fetches (phase-7.md item 7.16).
// ---------------------------------------------------------------------

/// The fetch a script fetch starts, as the transducer is given it: a
/// sub-fetch of renderer `r` that is a script fetch, under the renderer's
/// request id, on its tab and with its domain as partition key, whose
/// transducer state is `start` of the URL the kernel resolved and parsed:
/// the renderer's only contribution to the request is the URL text.
pub open spec fn script_fetch_started(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, request: u64, url: Seq<u8>, f: SubFetch) -> bool {
    &&& f.script
    &&& f.renderer == r.id && f.lock == r.lock && f.tab == r.tab && f.request == request
    &&& f.serial == subcount_of(s.subcounts, r.id, r.lock).0
    &&& f.partition == crate::domain::domain_of_renderer(rules, r)
    &&& f.started == s.now && !f.ended
    &&& exists|relative: Seq<u32>, resolved: Seq<u32>, parsed: clazel_url::url::spec::Url|
        clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) == Some(relative) && (urls.resolve)(r.url, relative) == Some(resolved)
            && (fetch.parse)(resolved) == Some(parsed) && f.fetch == clazel_fetch::transducer::spec::start(parsed).0
}

/// `theorem_script_fetch_shape` (item 7.16): whatever frame `bytes` renderer
/// `id` sends, if it is a `FetchScript { request, url }` the kernel accepts
/// (the sender is committed), then
/// - the step changes nothing but the sender's sub-fetch table and counts
///   (not the renderers, jar, storage, connections, counters, viewports,
///   titles or GPU records);
/// - it either leaves the table alone (refused, or finished at once) or adds
///   exactly one sub-fetch, a script fetch of the sender, on its tab and
///   under its domain's partition key, whose request is the transducer's
///   `start` of the URL the kernel resolved against the sender's committed
///   URL ([`script_fetch_started`]): a `GET` with no header, body, method,
///   mode or credentials mode of the renderer's, which is 5.19's request
///   shape;
/// - every output is for the sender and is a `ScriptFailed` or a script's
///   `ScriptResponse`, `ScriptBody` frames and `ScriptEnd` under the sender's
///   request id (never a `Style*` frame), or a connection the sender's
///   sub-fetch asks for.
pub open spec fn script_fetch_shape_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes });
    match find_by_id(s.renderers, id, 0) {
        None => true,
        Some(i) => match accepted_message(s.renderers[i], bytes) {
            Some(clazel_ipc::message::spec::Message::FetchScript { request, url }) => {
                let r = s.renderers[i];
                &&& r.committed
                &&& s1 == State { subfetches: s1.subfetches, subcounts: s1.subcounts, ..s }
                &&& (s1.subfetches == s.subfetches || exists|f: SubFetch| s1.subfetches == s.subfetches.push(f) && script_fetch_started(rules, urls, fetch, s, r, request, url, f))
                &&& forall|k: int|
                    0 <= k < out.len() ==> match #[trigger] out[k] {
                        Output::ToRenderer { id: x, bytes: b } => x == id && (b == script_failed_frame(request) || exists|doc: Document| b == #[trigger] script_frames(request, doc)),
                        Output::SubConnect { renderer: x, .. } => x == id,
                        _ => false,
                    }
            },
            _ => true,
        },
    }
}

// ---------------------------------------------------------------------
// URL updates (phase-7.md item 7.16).
// ---------------------------------------------------------------------

/// `theorem_url_update_same_origin` (item 7.16), the step: whatever frame
/// `bytes` renderer `id` sends, if it is an `UpdateUrl` the kernel accepts
/// (the sender is committed), then it has no output, and it either changes
/// nothing or changes only the sender's document URL ([`set_doc_url`] under
/// the sender's id and lock), to a URL `u` whose origin is the sender's lock,
/// a tuple origin: `pushState` and `replaceState` change a tab's URL only
/// to one with the same origin. The renderers (their committed URLs and
/// locks), the jar, storage, connections, counters and every other table
/// are unchanged.
pub open spec fn url_update_same_origin_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes });
    match find_by_id(s.renderers, id, 0) {
        None => true,
        Some(i) => match accepted_message(s.renderers[i], bytes) {
            Some(clazel_ipc::message::spec::Message::UpdateUrl { replace, url }) => {
                let r = s.renderers[i];
                &&& r.committed
                &&& out.len() == 0
                &&& (s1 == s || exists|u: Seq<u32>|
                    s1 == (State { doc_urls: set_doc_url(s.doc_urls, id, r.lock, u), ..s }) && r.lock is Tuple && (urls.origin_of)(u) == Some(r.lock))
            },
            _ => true,
        },
    }
}

/// `theorem_url_update_same_origin` (item 7.16), the state: in every
/// reachable state, the URL of every renderer's document ([`doc_url_of`],
/// what `Show` and `Paint` label its tab with) has the renderer's lock as
/// its lock, as its committed URL has (`theorem_lock_is_committed_origin`):
/// the address bar still names the document's origin.
pub open spec fn address_bar_origin_statement(urls: UrlFns, s: State) -> bool {
    forall|i: int|
        0 <= i < s.renderers.len() ==> lock_of_url(urls, doc_url_of(s.doc_urls, #[trigger] s.renderers[i]), s.renderers[i].id) == Some(s.renderers[i].lock)
}

// ---------------------------------------------------------------------
// `fetch()` and XHR (phase-7.md item 7.16).
// ---------------------------------------------------------------------

/// `theorem_cors_read` (item 7.16): whatever the network shell reports on a
/// `Fetch`'s connection, every frame the step gives its renderer is
/// `FetchFailed`, an opaque filtered response (no body), or the frames of
/// the response the transducer ended with, and then that response is one
/// the renderer may read ([`api_readable`]): a basic response, or, in mode
/// "cors", one that passed the CORS check. So a renderer receives the body
/// of a cross-origin response only if the CORS check passed; a "no-cors"
/// request never gives it one.
pub open spec fn cors_read_statement(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    renderer: nat,
    serial: nat,
    hop: nat,
    input: NetInput,
) -> bool {
    let out = step(rules, urls, fetch, s, Event::SubNet { renderer, serial, hop, input }).1;
    match subnet_target(s, renderer, serial) {
        Some(f) => f.api is Some ==> {
            let (fs, actions, ops) = clazel_fetch::transducer::spec::step(fetch.http, fetch.urls, f.fetch, input, subfetch_jar(fetch, s, f), s.now);
            forall|k: int|
                0 <= k < out.len() && (#[trigger] out[k]) is ToRenderer ==> {
                    &&& out[k]->ToRenderer_id == renderer
                    &&& (out[k]->ToRenderer_bytes == fetch_failed_frame(f.request) || out[k]->ToRenderer_bytes == fetch_opaque_frames(f.request) || readable_end(
                        fetch,
                        f.lock,
                        f.api->Some_0,
                        fs.req.origin_tainted,
                        f.request,
                        actions,
                        out[k]->ToRenderer_bytes,
                    ))
                }
        },
        None => true,
    }
}

/// `bytes` are the frames of the response the fetch ended with (`Done`, the
/// first ending action), and the renderer may read that response
/// ([`api_readable`]).
pub open spec fn readable_end(
    fetch: FetchFns,
    lock: clazel_origin::spec::Origin,
    mode: u64,
    tainted: bool,
    request: u64,
    actions: Seq<NetAction>,
    bytes: Seq<u8>,
) -> bool {
    match end_action(actions) {
        Some(clazel_fetch::transducer::spec::Action::Done { url, response }) => bytes == fetch_frames(request, response) && api_readable(
            fetch,
            lock,
            mode,
            tainted,
            url,
            response,
        ),
        _ => false,
    }
}

/// `theorem_orb` (item 7.16, 7.0(c) S1): whatever the network shell
/// reports on the connection of a "no-cors" sub-fetch (a style sheet, a
/// script, or a `Fetch` in mode "no-cors"), every frame the step gives a
/// renderer is for the sub-fetch's renderer, and is the sub-fetch's failure
/// frame ([`failed_frame_of`]: `StyleFailed`, `ScriptFailed` or
/// `FetchFailed`) unless the transducer ended with a response that is basic
/// or that opaque-response blocking allows ([`orb_passed`]). So a renderer
/// receives a cross-origin response to a "no-cors" request (whole, for a
/// sheet or a script; as an opaque response, for `fetch()`) only if ORB
/// allowed it.
pub open spec fn orb_statement(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    renderer: nat,
    serial: nat,
    hop: nat,
    input: NetInput,
) -> bool {
    let out = step(rules, urls, fetch, s, Event::SubNet { renderer, serial, hop, input }).1;
    match subnet_target(s, renderer, serial) {
        Some(f) => (f.api is None || f.api == Some(mode_no_cors())) ==> {
            let (fs, actions, ops) = clazel_fetch::transducer::spec::step(fetch.http, fetch.urls, f.fetch, input, subfetch_jar(fetch, s, f), s.now);
            forall|k: int|
                0 <= k < out.len() && (#[trigger] out[k]) is ToRenderer ==> {
                    &&& out[k]->ToRenderer_id == renderer
                    &&& (out[k]->ToRenderer_bytes == failed_frame_of(f) || orb_passed(fetch, f.lock, fs.req.origin_tainted, actions))
                }
        },
        None => true,
    }
}

/// The fetch ended (its first ending action) with a response that is basic
/// ([`basic_response`]) or that ORB allows ([`crate::orb::orb_allows`]).
pub open spec fn orb_passed(fetch: FetchFns, lock: clazel_origin::spec::Origin, tainted: bool, actions: Seq<NetAction>) -> bool {
    match end_action(actions) {
        Some(clazel_fetch::transducer::spec::Action::Done { url, response }) => basic_response(fetch, lock, tainted, url) || crate::orb::orb_allows(response),
        _ => false,
    }
}

/// `theorem_forbidden_headers` (item 7.16): for the shipped cookie rules
/// (`fetch.urls.rules == rules`), every request a sub-fetch sends
/// (`SubSend`, whatever the event) and every request a navigation sends on a
/// `Net` event (`Send`) is the wire form
/// ([`clazel_fetch::transducer::contract::is_wire_request`]) of a request
/// whose page headers name nothing Fetch forbids (§2.2.2, `Cookie`, `Origin`
/// and `Host` among them) and nothing the client sets itself
/// ([`clazel_fetch::request::spec::author_headers_ok`]). The page's headers
/// are the only lines a renderer chooses (`Origin`, `Cookie`, `Host` and the
/// rest are the kernel's), so no forbidden header a renderer supplied leaves
/// the kernel on them. (A navigation's request is sent only when the shell
/// reports its connection open, a `Net` event; that other events give no
/// `Send` is not part of this statement.)
pub open spec fn forbidden_headers_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let out = step(rules, urls, fetch, s, e).1;
    fetch.urls.rules == rules ==> forall|k: int|
        0 <= k < out.len() ==> match #[trigger] out[k] {
            Output::SubSend { bytes, .. } => header_safe_wire(bytes),
            Output::Send { bytes, .. } => e is Net ==> header_safe_wire(bytes),
            _ => true,
        }
}

/// `bytes` is the wire form of a request whose page headers are all ones
/// this client may send.
pub open spec fn header_safe_wire(bytes: Seq<u8>) -> bool {
    exists|url: clazel_url::url::spec::Url, req: clazel_fetch::request::spec::Req, cookie: Seq<u8>|
        #![trigger clazel_fetch::transducer::contract::is_wire_request(url, req, cookie, bytes)]
        clazel_fetch::transducer::contract::is_wire_request(url, req, cookie, bytes) && clazel_fetch::request::spec::author_headers_ok(req.headers)
}

// ---------------------------------------------------------------------
// Popups and `javascript:` URLs (phase-7.md item 7.16).
// ---------------------------------------------------------------------

/// Tab `t` is the tab of some renderer of `rs`.
pub open spec fn tab_open(rs: Seq<Renderer>, t: nat) -> bool {
    exists|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]).tab == t
}

/// The step from `s` to `s1` opened a tab: some renderer of `s1` is in a tab
/// no renderer of `s` was in. (A navigation replaces a tab's renderer, and
/// keeps its tab.)
pub open spec fn new_tab_in(s: State, s1: State) -> bool {
    exists|i: int| 0 <= i < s1.renderers.len() && !tab_open(s.renderers, (#[trigger] s1.renderers[i]).tab)
}

/// The number of `Tick` events in `t`: the kernel's clock steps, which
/// measure the activation window ([`activation_window`]).
pub open spec fn tick_count(t: Seq<Event>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        tick_count(t.drop_first()) + (if t[0] is Tick { 1nat } else { 0nat })
    }
}

/// `theorem_popup_needs_input` (item 7.16), the step: whatever frame `bytes`
/// renderer `id` sends, if the kernel opens a tab on it, the frame is a
/// committed renderer's `OpenTab`, the kernel held a live activation for the
/// sender before the step (its own record, [`activation_left`] above 0), and
/// the step spent it. A frame that finds no live activation opens no tab.
pub open spec fn popup_needs_activation_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    let s1 = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes }).0;
    new_tab_in(s, s1) ==> match find_by_id(s.renderers, id, 0) {
        None => false,
        Some(i) => {
            let r = s.renderers[i];
            &&& r.committed
            &&& accepted_message(r, bytes) matches Some(clazel_ipc::message::spec::Message::OpenTab { .. })
            &&& activation_left(s.acts, r) > 0
            &&& activation_left(s1.acts, r) == 0
        },
    }
}

/// `theorem_popup_needs_input` (item 7.16), the trace, with the window stated
/// as a number of kernel steps (see the modelling choices): over every run
/// from the kernel's first state, `u` and then the frame `bytes` of renderer
/// `id`, if that frame opens a tab, then an `Input` event of the user in `u`
/// was delivered to renderer `id` (the kernel's step on it sent `id` the
/// `Input` frame: the renderer was in the tab the host named), the input was
/// a click or a key, and fewer than [`activation_window`] `Tick` events
/// follow it in `u`. So a tab a renderer opens follows a user input to that
/// renderer within the window, and a renderer that was never given an input
/// opens none.
pub open spec fn popup_needs_input_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, u: Seq<Event>, id: nat, bytes: Seq<u8>) -> bool {
    let s = run_state(rules, urls, fetch, init_state(), u);
    let s1 = step(rules, urls, fetch, s, Event::FromRenderer { id, bytes }).0;
    new_tab_in(s, s1) ==> exists|j: int|
        0 <= j < u.len() && (#[trigger] u[j]) is Input && is_activating_input(u[j]->Input_input) && step(rules, urls, fetch, run_state(rules, urls, fetch, init_state(), u.take(j)), u[j]).1
            == seq![Output::ToRenderer { id, bytes: input_frame(u[j]->Input_input) }] && tick_count(u.subrange(j + 1, u.len() as int)) < activation_window()
}

/// `theorem_no_javascript_url` (item 7.16), the state: in every reachable
/// state no renderer, committed or not, holds a URL whose scheme is
/// `javascript` ([`UrlFns::is_javascript`]), and neither does any document
/// URL an `UpdateUrl` set. So the address bar never shows one and no
/// renderer is ever committed at one.
pub open spec fn no_javascript_url_statement(urls: UrlFns, s: State) -> bool {
    &&& forall|i: int| 0 <= i < s.renderers.len() ==> !(urls.is_javascript)((#[trigger] s.renderers[i]).url)
    &&& forall|k: int| 0 <= k < s.doc_urls.len() ==> !(urls.is_javascript)((#[trigger] s.doc_urls[k]).url)
}

/// `theorem_no_javascript_url` (item 7.16), the entry points: a `javascript:`
/// URL typed into a new tab (the host's `OpenTab`, with or without a script)
/// changes nothing and sends nothing, a commit at one changes nothing, and
/// a renderer's `Navigate`, `Submit`, `OpenTab` and `UpdateUrl` to one start
/// no navigation and open no tab (`lock_of_url` refuses it).
pub open spec fn javascript_refused_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, url: Seq<u32>, script: Option<Seq<u8>>, tab: nat, doc: Document) -> bool {
    (urls.is_javascript)(url) ==> {
        &&& step(rules, urls, fetch, s, Event::OpenTab { url, script }) == (s, seq![])
        &&& navigate_tab(urls, s, tab, url, doc) == (s, seq![])
    }
}

// ---------------------------------------------------------------------
// A page that stopped responding (phase-7.md 7.0(g)).
// ---------------------------------------------------------------------

/// `theorem_not_responding` (7.0(g)): the host's report that renderer `id`
/// stopped responding changes no state, and its outputs are exactly the
/// notice for the renderer's tab if that tab is visible (the host has sized
/// it), and nothing otherwise: nothing for a background tab, nothing for an
/// id that names no live renderer, and never a `Kill` (only the user ends a
/// page).
pub open spec fn not_responding_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::RendererUnresponsive { id });
    &&& s1 == s
    &&& out == match find_by_id(s.renderers, id, 0) {
        Some(i) => if find_viewport(s.viewports, s.renderers[i].tab, 0) is Some {
            seq![Output::NotResponding { tab: s.renderers[i].tab }]
        } else {
            seq![]
        },
        None => seq![],
    }
}

// ---------------------------------------------------------------------
// The GPU crash policy (phase-5.md item 5.17c).
// ---------------------------------------------------------------------

/// `theorem_gpu_exit_contained`: a GPU process's exit changes no other tab's
/// state or output. The step changes nothing but the crash policy's state;
/// every record but that of the exiting process's renderer is unchanged; and
/// every output is for that renderer (its new GPU process, its viewport) or
/// its tab (the notice), or is the host's [`Output::GpuAllSoftware`]. Another
/// tab's next start can change only through `s.gpu.demoted`, which
/// [`site_cannot_demote_others_statement`] bounds.
pub open spec fn gpu_exit_contained_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::GpuExited { id });
    &&& s1 == State { gpu: s1.gpu, ..s }
    &&& forall|x: nat, lock: clazel_origin::spec::Origin| x != id ==> gpu_rec_of(s1.gpu.recs, x, lock) == gpu_rec_of(s.gpu.recs, x, lock)
    &&& forall|k: int|
        0 <= k < out.len() ==> match #[trigger] out[k] {
            Output::Spawn { id: x, policy: p } => x == id && p != Policy::Renderer,
            Output::ToRenderer { id: x, .. } => x == id,
            Output::ToGpu { id: x, .. } => x == id,
            Output::GpuStopped { tab, url } => exists|i: int| 0 <= i < s.renderers.len() && s.renderers[i].id == id && s.renderers[i].tab == tab && s.renderers[i].url == url,
            Output::GpuAllSoftware => true,
            _ => false,
        }
}

/// `theorem_gpu_restart_bounded`: a GPU process that exits while drawing is
/// started again in the same mode only if its record does not already hold
/// two exits of that mode, the older within five minutes (300 seconds), and
/// then the record holds this exit and the newer of the two. So within any
/// five minutes a tab's GPU process is restarted in one mode at most twice
/// after exits in that mode; the third such exit moves it to software (rule
/// 2) or stops it (rule 4). A restart in another mode records no exit.
///
/// The numbers are written out here (`300`, two exits), not read from
/// `gpu_window` and `gpu_exits`, so that a change to those is a change to
/// what is proven.
pub open spec fn gpu_restart_bounded_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, Event::GpuExited { id });
    match find_by_id(s.renderers, id, 0) {
        None => out.len() == 0 && s1 == s,
        Some(i) => {
            let r = s.renderers[i];
            let g = gpu_of(s, r);
            &&& (g.running && out.contains(Output::Spawn { id, policy: gpu_policy(g.software) })) ==> {
                &&& !(g.exits.len() >= 2 && s.now - g.exits[1] < 300)
                &&& gpu_of(s1, r).exits == seq![s.now] + g.exits.take(if g.exits.len() >= 1 { 1int } else { 0int })
                &&& gpu_of(s1, r).software == g.software
            }
            &&& (out.contains(Output::Spawn { id, policy: gpu_policy(!g.software) }) ==> gpu_of(s1, r).exits.len() == 0)
            &&& (g.running && g.exits.len() >= 2 && s.now - g.exits[1] < 300 ==> !out.contains(Output::Spawn { id, policy: gpu_policy(g.software) }))
        },
    }
}

/// `theorem_site_cannot_demote_others`: every tab goes to software
/// (`gpu.demoted` set) only through one of: the host's `GpuSoftware`; a GPU
/// process exiting before `GpuReady` in hardware (the machine's GPU refused,
/// before any page reached the process); or a hardware exit while drawing of
/// a site, or the declassified count of one (`GpuSiteExit`), when at least
/// two **other** sites have hardware exits recorded within five minutes (300
/// seconds). With [`gpu_sites_wf`] those two are different sites, so exits
/// from fewer than three sites never change another site's mode.
pub open spec fn site_cannot_demote_others_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let s1 = step(rules, urls, fetch, s, e).0;
    (!s.gpu.demoted && s1.gpu.demoted) ==> match e {
        Event::GpuSoftware => true,
        Event::GpuSiteExit { lock } => two_other_sites(s.gpu.sites, crate::domain::domain_of_lock(rules, lock), s.now),
        Event::GpuExited { id } => match find_by_id(s.renderers, id, 0) {
            Some(i) => {
                let g = gpu_of(s, s.renderers[i]);
                (!g.running && !g.software && !g.stopped) || (g.running && !g.software && two_other_sites(
                    s.gpu.sites,
                    crate::domain::domain_of_renderer(rules, s.renderers[i]),
                    s.now,
                ))
            },
            None => false,
        },
        _ => false,
    }
}

/// Two entries of `sites` from sites other than `site`, within 300 seconds of
/// `now`.
pub open spec fn two_other_sites(sites: Seq<SiteExit>, site: crate::domain::Domain, now: int) -> bool {
    exists|a: int, b: int|
        0 <= a < b < sites.len() && sites[a].site != site && sites[b].site != site && now - sites[a].time < 300 && now - sites[b].time < 300
}

/// The sites the crash policy keeps are distinct, and at most two.
pub open spec fn gpu_sites_wf(sites: Seq<SiteExit>) -> bool {
    &&& sites.len() <= 2
    &&& forall|a: int, b: int| 0 <= a < b < sites.len() ==> sites[a].site != sites[b].site
}

/// Every step keeps [`gpu_sites_wf`] (with `theorem_site_cannot_demote_others`:
/// the two other sites are different sites).
pub open spec fn gpu_sites_wf_kept_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    gpu_sites_wf(s.gpu.sites) ==> gpu_sites_wf(step(rules, urls, fetch, s, e).0.gpu.sites)
}

/// `theorem_paint_after_restart` (5.18's paint theorems restated over
/// restarts): after the host's `GpuExited` of renderer `id`'s GPU process,
/// its record is not running; and a frame from the GPU process of a renderer
/// whose record is not running is never a `Paint`. So a message on `id`'s
/// socket from an exited process (or from its successor before `GpuReady`)
/// is never painted.
pub open spec fn paint_after_restart_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, id: nat, bytes: Seq<u8>) -> bool {
    &&& match find_by_id(s.renderers, id, 0) {
        Some(i) => !gpu_of(step(rules, urls, fetch, s, Event::GpuExited { id }).0, s.renderers[i]).running,
        None => true,
    }
    &&& match find_by_id(s.renderers, id, 0) {
        Some(i) => !gpu_of(s, s.renderers[i]).running ==> forall|k: int|
            0 <= k < step(rules, urls, fetch, s, Event::FromGpu { id, bytes }).1.len() ==> !(#[trigger] step(rules, urls, fetch, s, Event::FromGpu { id, bytes }).1[k] is Paint),
        None => true,
    }
}


// ---------------------------------------------------------------------
// Item 6.16: navigations with a body.
//
// Committed before the proofs (CLAUDE.md rule 3). The proofs are in
// `body_theorems.rs`.
// ---------------------------------------------------------------------

/// The body of the request of renderer `r`'s navigation in flight: none if it
/// is not navigating or the request has none.
pub open spec fn nav_body(r: Renderer) -> Option<clazel_fetch::request::spec::Payload> {
    match r.pending {
        Some(n) => n.fetch.req.body,
        None => None,
    }
}

/// The body that event `e`, in state `s`, hands a tab: the body of a `Submit`
/// the sender may send whose request the kernel builds
/// ([`submit_request`]), with the sender's tab; nothing for any other event.
/// (It does not ask whether the URL resolves or is locked: it lists every
/// body a renderer gave, and a theorem that a body came from here is the
/// stronger for it.)
pub open spec fn event_submitted(s: State, e: Event) -> Option<(nat, clazel_fetch::request::spec::Payload)> {
    match e {
        Event::FromRenderer { id, bytes } => match find_by_id(s.renderers, id, 0) {
            None => None,
            Some(i) => match accepted_message(s.renderers[i], bytes) {
                Some(clazel_ipc::message::spec::Message::Submit { method, content_type, body, .. }) => match submit_request(s.renderers[i], method, content_type, body) {
                    Some(req) => match req.body {
                        Some(p) => Some((s.renderers[i].tab, p)),
                        None => None,
                    },
                    None => None,
                },
                _ => None,
            },
        },
        _ => None,
    }
}

/// Some event of the trace `t`, run from `s`, hands tab `tab` the body `p`
/// ([`event_submitted`]).
pub open spec fn submitted_in(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, t: Seq<Event>, tab: nat, p: clazel_fetch::request::spec::Payload) -> bool
    decreases t.len(),
{
    if t.len() == 0 {
        false
    } else {
        event_submitted(s, t[0]) == Some((tab, p)) || submitted_in(rules, urls, fetch, step(rules, urls, fetch, s, t[0]).0, t.drop_first(), tab, p)
    }
}

/// The trace has no `SubmitTab`: the host shell cannot produce one (it has
/// no record for it), it exists to say what a `Submit` of another domain
/// leaves in a purge.
pub open spec fn no_submit_tab(t: Seq<Event>) -> bool {
    forall|k: int| 0 <= k < t.len() ==> !((#[trigger] t[k]) is SubmitTab)
}

/// `bytes` ends with `tail`: it is some octets, then `tail`.
pub open spec fn ends_with(bytes: Seq<u8>, tail: Seq<u8>) -> bool {
    tail.len() <= bytes.len() && bytes.subrange(bytes.len() - tail.len(), bytes.len() as int) == tail
}

/// `theorem_body_from_requester` (item 6.16): in any state a run of the
/// kernel from the initial state reaches, by a trace with no `SubmitTab`,
///
/// - every body of a navigation in flight is the body of a `Submit` that
///   the renderer of that tab sent (a frame the kernel accepted from a
///   renderer whose tab it is, at some step of the trace): nothing else
///   makes a request body, not a `NavigateTab`, an `OpenTab`, another tab's
///   `Submit`, a redirect (which keeps or drops the body);
/// - and, for a `Net` event, every octet of a `Send` after the head is the
///   body of the request of the navigation the connection belongs to, so
///   (by the first clause, with that navigation's tab) a body octet on the
///   wire is from the `Submit` of the tab whose connection carries it.
///
/// (The second clause is item 3.6's `is_wire_request`
/// ([`clazel_fetch::transducer::contract::is_wire_request`]): the
/// serialization of a valid request, then `body_bytes` of the request.)
pub open spec fn body_from_requester_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, t: Seq<Event>, conn: nat, input: NetInput) -> bool {
    let s = run_state(rules, urls, fetch, init_state(), t);
    &&& forall|j: int|
        0 <= j < s.renderers.len() && nav_body(#[trigger] s.renderers[j]) is Some ==> submitted_in(rules, urls, fetch, init_state(), t, s.renderers[j].tab, nav_body(s.renderers[j])->Some_0)
    &&& match net_target(s, conn) {
        None => true,
        Some((c, _, nav)) => {
            let out = step(rules, urls, fetch, s, Event::Net { conn, input }).1;
            &&& nav.fetch.req.body is Some ==> submitted_in(rules, urls, fetch, init_state(), t, c.tab, nav.fetch.req.body->Some_0)
            &&& forall|k: int|
                0 <= k < out.len() ==> match #[trigger] out[k] {
                    Output::Send { bytes, .. } => ends_with(bytes, clazel_fetch::request::spec::body_bytes(nav.fetch.req)),
                    _ => true,
                }
        },
    }
}

/// `theorem_body_sent_once` (item 6.16), in the steps the kernel takes:
///
/// - an event that starts a navigation (a `NavigateTab`, a `SubmitTab`, a
///   renderer's frame, which is a `Navigate`, a `Submit` or another message)
///   gives no `Send`: a body is not sent when the navigation starts;
/// - a `Net` event on a connection that is not open, or whose tab's renderer
///   is gone or not navigating (the navigation was replaced, ended or
///   cancelled, or the renderer exited), changes nothing and gives nothing;
/// - a `Net` event gives a `Send` only on `Connected` for a fetch that is
///   connecting, and then that `Send` is its only output: so the request
///   (the body with it) is written once for each connection the transducer
///   asks for, and item 3.6's `theorem_requests_bounded` (at most one
///   `Connect` per hop, at most 21 hops) bounds the sends of a navigation:
///   one, and one more for each 307 or 308 it follows
///   (`theorem_redirect_method`).
///
/// (That the connections of a replaced, ended or cancelled navigation are
/// gone from the table is `theorem_connection_ownership` and `conns_wf`'s
/// backing of every connection by a navigating renderer; it is not restated.)
pub open spec fn body_sent_once_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> bool {
    let (s1, out) = step(rules, urls, fetch, s, e);
    &&& (e is NavigateTab || e is SubmitTab || e is FromRenderer) ==> forall|k: int| 0 <= k < out.len() ==> !((#[trigger] out[k]) is Send)
    &&& (e is Net ==> match net_target(s, e->Net_conn) {
        None => s1 == s && out == Seq::<Output>::empty(),
        Some((_, _, nav)) => forall|k: int|
            0 <= k < out.len() && (#[trigger] out[k]) is Send ==> nav.fetch.phase is Connecting && e->Net_input is Connected && out.len() == 1,
    })
}

/// `theorem_redirect_method` (item 6.16), at the kernel: the transducer step
/// the kernel takes for a `Net` event ([`net_transducer_step`]) gives the
/// request RFC 9110 §15.4 and HTTP-redirect fetch step 12 say
/// ([`clazel_fetch::transducer::contract::redirect_method`]): a `Net` event
/// that follows a redirect gives a request whose method and body are
/// `rewrite_for_redirect`'s of the response's status (301 and 302: a `POST`
/// becomes a `GET` with no body; 303: every method but `GET` and `HEAD`
/// does; 307 and 308 keep both), and any other `Net` event leaves the request
/// as it was.
pub open spec fn redirect_method_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    match net_target(s, conn) {
        None => true,
        Some((_, _, nav)) => clazel_fetch::transducer::contract::redirect_method(fetch.http, fetch.urls, nav.fetch, input, s.jar, s.now),
    }
}

/// `theorem_post_cookies` (item 6.16), at the kernel: for the fetch a `Net`
/// event steps, a cookie that §5.8.3 step 3 would return for a request that
/// is not same-site (§5.2), of a `POST`, has `SameSite=None`, and a request
/// whose initiator's site is not the target's is not same-site
/// ([`clazel_fetch::transducer::contract::post_cookies`]); and every `Send` is
/// [`wire_cookies_statement`]'s: its `Cookie` field is the serialization of
/// that retrieval. So a `SameSite=Lax` or `Strict` cookie is not sent on a
/// cross-site `POST`.
pub open spec fn post_cookies_statement(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> bool {
    &&& match net_target(s, conn) {
        None => true,
        Some((_, _, nav)) => clazel_fetch::transducer::contract::post_cookies(fetch.urls, nav.fetch),
    }
    &&& wire_cookies_statement(rules, urls, fetch, s, conn, input)
}

} // verus!
