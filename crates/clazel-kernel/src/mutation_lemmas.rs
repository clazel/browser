//! Lemmas the kill certificates of `mutations.json` instantiate: small
//! consequences of `spec.rs` that item 2.11's theorems rest on, phrased so
//! that a concrete instance can be evaluated by Verus's `compute_only`
//! (which evaluates sequences and enums but not maps or quantifiers).

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// A renderer with the given id and lock, committed to the URL `a`.
pub open spec fn ml_renderer(id: nat, lock: clazel_origin::spec::Origin) -> Renderer {
    Renderer { committed: true, id, tab: id, url: seq![0x61u32], lock, pending: None }
}

/// A tuple origin of host `a` with the given scheme.
pub open spec fn ml_tuple(scheme: Seq<u32>) -> clazel_origin::spec::Origin {
    clazel_origin::spec::Origin::Tuple { scheme, host: clazel_url::host::spec::Host::Domain(seq![0x61u32]), port: None, domain: None }
}

/// URL functions under which every URL has the tuple origin of scheme `a`.
pub open spec fn ml_urls_a() -> UrlFns {
    UrlFns {
        origin_of: |u: Seq<u32>| Some(ml_tuple(seq![0x61u32])),
        path_of: |u: Seq<u32>| Seq::<u8>::empty(),
        is_javascript: |u: Seq<u32>| false,
        resolve: |b: Seq<u32>, i: Seq<u32>| None::<Seq<u32>>,
    }
}

/// A state with one renderer (id 0, opaque lock 0) and counter 1.
pub open spec fn ml_state_one() -> State {
    State {
        renderers: seq![ml_renderer(0, clazel_origin::spec::Origin::Opaque(0nat))],
        jar: Seq::empty(),
        storage: Map::empty(),
        next_id: 1,
        conns: Seq::empty(),
        next_conn: 0,
        now: 0,
        viewports: Seq::empty(),
        titles: Seq::empty(),
        subfetches: Seq::empty(),
        subcounts: Seq::empty(),
        gpu: init_gpu(),
        doc_urls: Seq::empty(),
        acts: Seq::empty(),
    }
}

/// A reply names its sender and carries exactly the frame of its message.
pub proof fn ml_reply_for_sender(r: Renderer, m: clazel_ipc::message::spec::Message)
    ensures
        reply(r, m).len() == 1,
        reply(r, m)[0] == (Output::ToRenderer { id: r.id, bytes: reply_frame(m) }),
{
}

/// The request URL of a cookie call has the lock's scheme.
pub proof fn ml_request_scheme(urls: UrlFns, r: Renderer)
    ensures
        request_url_of(urls, r).scheme == clazel_cookie::matching::spec::narrow(lock_scheme(r.lock)),
{
}

/// A cookie call from a document is a "non-HTTP" API call.
pub proof fn ml_document_context_non_http(lock: clazel_origin::spec::Origin)
    ensures
        clazel_cookie::storage::spec::is_non_http(document_context(lock)),
{
}

/// A tuple lock of scheme `ftp` is cookie-averse, whatever its host.
pub proof fn ml_ftp_is_cookie_averse(on_public_suffix: bool)
    ensures
        cookie_averse_given(ml_tuple(seq![0x66u32, 0x74, 0x70]), on_public_suffix),
{
}

/// A document on a public-suffix host is cookie-averse: the getter returns
/// the empty string and the setter does nothing (so no cookie with a
/// public-suffix domain is ever created, and RFC 6265bis §5.7 step 16 never
/// reads across cookie roots). `cookie_averse(rules, lock)` is
/// `cookie_averse_given(lock, lock_on_public_suffix(rules, lock))`.
pub proof fn ml_public_suffix_is_cookie_averse(lock: clazel_origin::spec::Origin)
    ensures
        cookie_averse_given(lock, true),
{
}

/// Navigating to a different lock gives the new renderer that lock.
pub proof fn ml_navigate_new_lock(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, script: Document, i: int, l: clazel_origin::spec::Origin)
    requires
        0 <= i < s.renderers.len(),
        find_by_tab(s.renderers, tab, 0) == Some(i),
        lock_of_url(urls, url, s.next_id) == Some(l),
        !(l is Tuple && l == s.renderers[i].lock),
    ensures
        navigate_tab(urls, s, tab, url, script).0.renderers[i].lock == l,
{
}

/// The `Commit` to a spawned renderer is for the URL and script given.
pub proof fn ml_navigate_commit(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, script: Document, i: int, l: clazel_origin::spec::Origin)
    requires
        0 <= i < s.renderers.len(),
        find_by_tab(s.renderers, tab, 0) == Some(i),
        lock_of_url(urls, url, s.next_id) == Some(l),
        !(l is Tuple && l == s.renderers[i].lock),
    ensures
        navigate_tab(urls, s, tab, url, script).1.last() == (Output::ToRenderer { id: s.next_id, bytes: commit_frames(url, script) }),
{
}

/// `find_key` finds a key that is the one asked for.
pub proof fn ml_find_key(list: Seq<StorageEntry>, key: Seq<u8>)
    ensures
        find_key(list, key, 0) matches Some(k) ==> (0 <= k < list.len() && list[k].key == key),
{
    super::invariant::lemma_find_key(list, key, 0);
}

// ---------------------------------------------------------------------
// Item 3.7: a navigation is a fetch.
//
// The certified mutations of the join's decisions: stale and unknown
// connections, connection ownership and the partition key, the application
// of the jar operations, the commit and the ending of a fetch, closing a
// tab's connections, and what is written to a connection.
// ---------------------------------------------------------------------

/// A `Set-Cookie` line that does not parse, for `https://a.com/x`.
pub open spec fn ml_store() -> HttpStore {
    HttpStore {
        line: Seq::<u8>::empty(),
        url: clazel_cookie::storage::examples::https_url(clazel_cookie::storage::examples::s_a_com(), clazel_cookie::storage::examples::p_x()),
        ctx: clazel_cookie::storage::examples::http_request(),
    }
}

/// The same line for the public suffix `com`.
pub open spec fn ml_store_com() -> HttpStore {
    HttpStore {
        url: clazel_cookie::storage::examples::https_url(clazel_cookie::storage::examples::s_com(), clazel_cookie::storage::examples::p_x()),
        ..ml_store()
    }
}

/// A URL record with nothing in it: the transducer state of
/// [`ml_s_nav`] needs one.
pub open spec fn ml_url0() -> clazel_url::url::spec::Url {
    clazel_url::url::spec::Url {
        scheme: Seq::<u32>::empty(),
        username: Seq::<u32>::empty(),
        password: Seq::<u32>::empty(),
        host: None,
        port: None,
        path: clazel_url::url::spec::UrlPath::List(Seq::<Seq<u32>>::empty()),
        query: None,
        fragment: None,
    }
}

/// A navigation to `c`, just started.
pub open spec fn ml_nav(c: u32) -> Navigation {
    Navigation {
        url: seq![c],
        fetch: clazel_fetch::transducer::spec::State { url: ml_url0(), redirects: 0, phase: clazel_fetch::transducer::spec::Phase::Connecting, req: clazel_fetch::request::spec::get_req(), tainted: false },
        partition: crate::domain::Domain::Opaque(0),
    }
}

/// A state with one renderer (id 0, opaque lock 0) navigating to `c`, and
/// the counter 1.
pub open spec fn ml_s_nav(c: u32) -> State {
    State { renderers: seq![Renderer { pending: Some(ml_nav(c)), ..ml_renderer(0, clazel_origin::spec::Origin::Opaque(0nat)) }], ..ml_state_one() }
}

/// A request URL with the given host.
pub open spec fn ml_req(host: Option<clazel_cookie::matching::spec::CanonicalHost>) -> clazel_cookie::storage::spec::RequestUrl {
    clazel_cookie::storage::spec::RequestUrl { scheme: seq![0x61u8], host, path: Seq::<u8>::empty() }
}

/// A navigation that ends without a commit leaves the renderer no longer
/// navigating.
pub proof fn ml_fail_clears_pending(s: State, i: int, code: u64)
    requires
        0 <= i < s.renderers.len(),
    ensures
        fail_navigation(s, i, s.renderers[i], code).0.renderers[i].pending is None,
{
}

/// A commit to another origin gives a new renderer that is not navigating.
pub proof fn ml_commit_clears_pending(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, script: Document, i: int, l: clazel_origin::spec::Origin)
    requires
        0 <= i < s.renderers.len(),
        find_by_tab(s.renderers, tab, 0) == Some(i),
        lock_of_url(urls, url, s.next_id) == Some(l),
        !(l is Tuple && l == s.renderers[i].lock),
    ensures
        navigate_tab(urls, s, tab, url, script).0.renderers[i].pending is None,
{
}

/// A response's cookie is never stored for a request to a public suffix.
pub proof fn ml_store_public_suffix_refused(url: clazel_cookie::storage::spec::RequestUrl)
    ensures
        !store_allowed_given(url, true),
{
}

/// ... nor for a request with an empty host name.
pub proof fn ml_store_empty_host_refused(url: clazel_cookie::storage::spec::RequestUrl, on_public_suffix: bool)
    requires
        url.host matches Some(h) && h.name.len() == 0,
    ensures
        !store_allowed_given(url, on_public_suffix),
{
}

/// ... nor for a request with no host.
pub proof fn ml_store_no_host_refused(url: clazel_cookie::storage::spec::RequestUrl, on_public_suffix: bool)
    requires
        url.host is None,
    ensures
        !store_allowed_given(url, on_public_suffix),
{
}

/// A line that may not be stored leaves the jar as it was.
pub proof fn ml_store_one_refused(rules: Seq<clazel_psl::spec::Rule>, jar: Seq<clazel_cookie::storage::spec::Cookie>, st: HttpStore, now: int)
    requires
        !store_allowed(rules, st.url),
    ensures
        store_one(rules, jar, st, now) == jar,
{
}

/// One connection (id 1, tab 0) in a state with one navigating renderer
/// (id 0, tab 0, opaque lock 0), and the counters 1 and 2.
pub open spec fn ml_conn() -> Connection {
    Connection {
        id: 1,
        tab: 0,
        endpoint: Endpoint { host: seq![0x61u8], port: 80, tls: false },
        partition: crate::domain::Domain::Opaque(0nat),
    }
}

/// [`ml_conn`] in [`ml_s_nav`].
pub open spec fn ml_s_conn() -> State {
    State { conns: seq![ml_conn()], next_conn: 2, ..ml_s_nav(0x61u32) }
}

/// The endpoint of a connection a transducer `Connect` asks for.
pub open spec fn ml_endpoint() -> Endpoint {
    Endpoint { host: seq![0x62u8], port: 81, tls: false }
}

/// A response with a status line and a body.
pub open spec fn ml_response(body: Seq<u8>) -> clazel_http::message::spec::Response {
    clazel_http::message::spec::Response {
        status_line: clazel_http::message::spec::StatusLine { major: 1, minor: 1, status: 200, reason: Seq::<u8>::empty() },
        fields: Seq::<clazel_http::message::spec::FieldLine>::empty(),
        body,
    }
}

/// The transducer of [`crate::counterexamples::ce_fetch`], whose parser
/// accepts no navigation URL.
pub open spec fn ml_fetch_unparsed() -> FetchFns {
    FetchFns { parse: |u: Seq<u32>| None::<clazel_url::url::spec::Url>, ..crate::counterexamples::ce_fetch() }
}

/// A `Net` event for a connection that is not open changes nothing and gives
/// nothing.
pub proof fn ml_net_unknown_ignored(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput)
    requires
        net_target(s, conn) is None,
    ensures
        net(rules, urls, fetch, s, conn, input) == (s, Seq::<Output>::empty()),
{
}

/// A connection is its tab's: a `Net` event for an open connection of a tab
/// whose renderer is navigating is acted on.
pub proof fn ml_net_target_owner(s: State, conn: nat, ci: int, i: int)
    requires
        find_conn(s.conns, conn, 0) == Some(ci),
        0 <= ci < s.conns.len(),
        find_by_tab(s.renderers, s.conns[ci].tab, 0) == Some(i),
        0 <= i < s.renderers.len(),
        s.renderers[i].pending is Some,
    ensures
        net_target(s, conn) is Some,
{
}

/// A new connection has the next id and is the tab's, in the partition of
/// the navigation; the counter advances; the shell is asked for exactly it.
pub proof fn ml_open_connection(s: State, tab: nat, partition: crate::domain::Domain, endpoint: Endpoint)
    ensures
        open_connection(s, tab, partition, endpoint).1 == s.next_conn,
        open_connection(s, tab, partition, endpoint).0.conns == s.conns.push(Connection { id: s.next_conn, tab, endpoint, partition }),
        open_connection(s, tab, partition, endpoint).0.next_conn == s.next_conn + 1,
        open_connection(s, tab, partition, endpoint).2 == seq![Output::Connect { conn: s.next_conn, host: endpoint.host, port: endpoint.port, tls: endpoint.tls }],
{
}

/// A `Retrieved` jar operation is RFC 6265bis §5.8.3 step 5's update (and
/// the eviction of expired cookies).
pub proof fn ml_apply_net_op_retrieved(
    rules: Seq<clazel_psl::spec::Rule>,
    jar: Seq<clazel_cookie::storage::spec::Cookie>,
    url: clazel_cookie::storage::spec::RequestUrl,
    ctx: clazel_cookie::storage::spec::RequestContext,
    now: int,
)
    ensures
        apply_net_op(rules, jar, clazel_fetch::transducer::spec::JarOp::Retrieved { url, ctx, now }) == clazel_cookie::storage::spec::jar_after_retrieval(rules, jar, url, ctx, now),
{
}

/// A `Stored` jar operation for a request that may not store leaves the jar
/// as it was.
pub proof fn ml_apply_net_op_stored_refused(
    rules: Seq<clazel_psl::spec::Rule>,
    jar: Seq<clazel_cookie::storage::spec::Cookie>,
    line: Seq<u8>,
    url: clazel_cookie::storage::spec::RequestUrl,
    ctx: clazel_cookie::storage::spec::RequestContext,
    now: int,
)
    requires
        !store_allowed(rules, url),
    ensures
        apply_net_op(rules, jar, clazel_fetch::transducer::spec::JarOp::Stored { line, url, ctx, now }) == jar,
{
}

/// The final response commits to the tab's renderer the document at the
/// serialization of its URL with the response's body.
pub proof fn ml_carry_out_done(
    urls: UrlFns,
    s: State,
    tab: nat,
    partition: crate::domain::Domain,
    cur: Option<nat>,
    url: clazel_url::url::spec::Url,
    response: clazel_http::message::spec::Response,
    i: int,
    l: clazel_origin::spec::Origin,
)
    requires
        s.conns =~= Seq::<Connection>::empty(),
        find_by_tab(s.renderers, tab, 0) == Some(i),
        scalar_url(clazel_url::url::spec::url_serializer(url, false)),
        lock_of_url(urls, clazel_url::url::spec::url_serializer(url, false), s.next_id) == Some(l),
        !(l is Tuple && l == s.renderers[i].lock),
    ensures
        carry_out(urls, s, tab, partition, cur, seq![clazel_fetch::transducer::spec::Action::Done { url, response }]).1.last() == (Output::ToRenderer {
            id: s.next_id,
            bytes: commit_frames(
                clazel_url::url::spec::url_serializer(url, false),
                Document { content_type: response_document(response).content_type, kind: kind_document(), body: response.body },
            ),
        }),
{
    crate::counterexamples::lemma_co_commit_spawn(urls, s, tab, clazel_url::url::spec::url_serializer(url, false), response_document(response), i, l);
    reveal_with_fuel(carry_out, 2);
}

/// A failed fetch ends the navigation: the tab's renderer is no longer
/// navigating.
pub proof fn ml_carry_out_fail(urls: UrlFns, s: State, tab: nat, partition: crate::domain::Domain, cur: Option<nat>, why: clazel_fetch::transducer::spec::Reason, i: int)
    requires
        find_by_tab(s.renderers, tab, 0) == Some(i),
        0 <= i < s.renderers.len(),
    ensures
        carry_out(urls, s, tab, partition, cur, seq![clazel_fetch::transducer::spec::Action::Fail(why)]).0.renderers[i].pending is None,
{
    reveal_with_fuel(carry_out, 2);
    let (s1, closes) = close_tab_conns(s, tab);
    assert(s1.renderers =~= s.renderers);
}

/// Closing the connections of a tab leaves none of them.
pub proof fn ml_close_tab_conns(s: State, tab: nat)
    ensures
        close_tab_conns(s, tab).0.conns == without_tab(s.conns, tab),
{
}

/// A new navigation of a tab closes the connections the tab has: its
/// outputs start with their `Close`s.
pub proof fn ml_begin_closes(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, tab: nat, url: Seq<u32>, i: int)
    requires
        find_by_tab(s.renderers, tab, 0) == Some(i),
        0 <= i < s.renderers.len(),
        lock_of_url(urls, url, s.next_id) is Some,
        closes_of_tab(s.conns, tab).len() > 0,
    ensures
        begin_navigation(rules, urls, fetch, s, tab, url, clazel_fetch::request::spec::get_req()).1[0] == closes_of_tab(s.conns, tab)[0],
{
}

/// A commit closes the connections of its tab: its outputs start with their
/// `Close`s.
pub proof fn ml_commit_closes(urls: UrlFns, s: State, tab: nat, href: Seq<u32>, body: Document)
    requires
        closes_of_tab(s.conns, tab).len() > 0,
    ensures
        commit_navigation(urls, s, tab, href, body).1[0] == closes_of_tab(s.conns, tab)[0],
{
}

/// A `Send` is written to the connection the actions are for, with the
/// octets the transducer built.
pub proof fn ml_carry_out_send(urls: UrlFns, s: State, tab: nat, partition: crate::domain::Domain, c: nat, bytes: Seq<u8>)
    ensures
        carry_out(urls, s, tab, partition, Some(c), seq![clazel_fetch::transducer::spec::Action::Send(bytes)]).1 == seq![Output::Send { conn: c, bytes }],
{
    reveal_with_fuel(carry_out, 2);
}

/// A `Close` closes the connection the actions are for and forgets it.
pub proof fn ml_carry_out_close(urls: UrlFns, s: State, tab: nat, partition: crate::domain::Domain, c: nat)
    ensures
        carry_out(urls, s, tab, partition, Some(c), seq![clazel_fetch::transducer::spec::Action::Close]).0.conns == without_conn(s.conns, c),
{
    reveal_with_fuel(carry_out, 2);
}

// ---------------------------------------------------------------------
// Item 4.12: display and commits.
// ---------------------------------------------------------------------

/// A renderer's `Display` is shown for its tab, under its URL, with what
/// it displays: the core of `theorem_show_only_own_tab` and
/// `theorem_address_bar_integrity`.
pub proof fn ml_display_shows(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, title: Seq<u8>, text: Seq<u8>, links: Seq<Seq<u8>>)
    ensures
        handle_message(rules, urls, fetch, s, r, clazel_ipc::message::spec::Message::Display { title, text, links }) == (
            s,
            seq![Output::Show { tab: r.tab, url: doc_url_of(s.doc_urls, r), title, text, links }],
        ),
{
}

/// A renderer that is not committed may not send `Display`: the case
/// `theorem_address_bar_integrity` excludes.
pub proof fn ml_uncommitted_display(r: Renderer, bytes: Seq<u8>)
    requires
        !r.committed,
        decode_renderer_frame(bytes) matches Some(m) && m is Display,
    ensures
        accepted_message(r, bytes) is None,
{
}

/// A tab opened without a script, whose fetch cannot start, is not
/// committed after its `OpenTab`: the step writes to its renderer only the
/// `Error`, which is no commit (`theorem_committed_only_after_commit` over
/// the one-event run, and `lemma_error_is_not_a_commit`).
pub proof fn ml_open_tab_uncommitted(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, url: Seq<u32>)
    requires
        lock_of_url(urls, url, 0) is Some,
        (fetch.parse)(url) is None,
    ensures
        step(rules, urls, fetch, init_state(), Event::OpenTab { url, script: None }).0.renderers.len() > 0,
        !step(rules, urls, fetch, init_state(), Event::OpenTab { url, script: None }).0.renderers[0].committed,
{
    let e = Event::OpenTab { url, script: None };
    let t = seq![e];
    let s = init_state();
    let (s1, out) = step(rules, urls, fetch, s, e);
    crate::commit_theorems::theorem_committed_only_after_commit(rules, urls, fetch, t);
    assert(t[0] == e);
    assert(t.drop_first() =~= Seq::<Event>::empty());
    assert(run_state(rules, urls, fetch, s1, Seq::<Event>::empty()) == s1);
    assert(run_outputs(rules, urls, fetch, s1, Seq::<Event>::empty()) =~= Seq::<Output>::empty());
    assert(run_state(rules, urls, fetch, s, t) == s1);
    assert(run_outputs(rules, urls, fetch, s, t) =~= out);
    // The step: `Spawn`, the tab's `Close`s, and the `Error` of the failed
    // navigation.
    let lock = lock_of_url(urls, url, 0)->Some_0;
    let rn = Renderer { committed: false, id: 0, tab: 0, url, lock, pending: None };
    let sp = State { renderers: s.renderers.push(rn), next_id: 1, ..s };
    assert(sp.renderers =~= seq![rn]);
    assert(find_by_tab(sp.renderers, 0, 0) == Some(0int));
    let (s0, closes) = close_tab_conns(sp, 0);
    crate::net_theorems::lemma_closes_of_tab(sp.conns, 0);
    let error = reply(rn, clazel_ipc::message::spec::Message::Error { code: error_bad_url() });
    assert(out =~= seq![Output::Spawn { id: 0, policy: Policy::Gpu }, Output::Spawn { id: 0, policy: Policy::Renderer }] + (closes + error));
    assert(s1.renderers =~= seq![Renderer { pending: None, ..rn }]);
    if s1.renderers[0].committed {
        let r = s1.renderers[0];
        assert(crate::statements::commit_sent(out, r.id, r.url));
        let (k, doc) = choose|k: int, doc: Document|
            #![trigger out[k], commit_frames(r.url, doc)]
            0 <= k < out.len() && out[k] == Output::ToRenderer { id: r.id, bytes: commit_frames(r.url, doc) };
        crate::commit_theorems::lemma_error_is_not_a_commit(error_bad_url(), r.url, doc);
        if 2 <= k < 2 + closes.len() {
            assert(out[k] == closes[k - 2]);
        }
    }
}

// ---------------------------------------------------------------------
// Item 5.18: surfaces, viewports and input. The certified mutations of the
// paint and input decisions; each lemma below is a fact the proofs rest on,
// at a state small enough for a certificate to evaluate.
// ---------------------------------------------------------------------

/// Renderer 1 of tab 0, committed or not.
pub open spec fn ml_gpu_renderer(committed: bool) -> Renderer {
    Renderer { committed, id: 1, tab: 0, url: seq![0x61u32], lock: clazel_origin::spec::Origin::Opaque(1nat), pending: None }
}

/// A state with [`ml_gpu_renderer`] alone, and tab 0 sized 10 by 10 or not
/// sized.
pub open spec fn ml_gpu_state(committed: bool, sized: bool) -> State {
    State {
        renderers: seq![ml_gpu_renderer(committed)],
        jar: Seq::empty(),
        storage: Map::empty(),
        next_id: 2,
        conns: Seq::empty(),
        next_conn: 0,
        now: 0,
        viewports: if sized {
            seq![TabViewport { tab: 0, viewport: Viewport { width: 10, height: 10, scale: 1 } }]
        } else {
            Seq::empty()
        },
        titles: Seq::empty(),
        subfetches: Seq::empty(),
        subcounts: Seq::empty(),
        // Item 5.17c: its GPU process said `GpuReady`, so its frames paint.
        gpu: GpuState {
            recs: seq![GpuRec { id: 1, lock: clazel_origin::spec::Origin::Opaque(1nat), software: false, running: true, stopped: false, exits: seq![] }],
            demoted: false,
            sites: seq![],
        },
        doc_urls: Seq::empty(),
        acts: Seq::empty(),
    }
}

/// The frame of `FrameReady { buffer, 1, 1 }` (`buffer` below 24).
pub open spec fn ml_frame_ready(buffer: u8) -> Seq<u8> {
    seq![0x00u8, 0x00, 0x00, 0x05, 0x84, 0x0F, buffer, 0x01, 0x01]
}

/// A click at (1, 1).
pub open spec fn ml_click() -> UserInput {
    UserInput { kind: 0, x: 1, y: 1, negative: false, delta: 0, key: 0 }
}

/// A `Paint` of a GPU process's frame is for its renderer's tab, of a
/// committed renderer, of a buffer of the ring, and fits the tab's viewport:
/// what `theorem_paint_only_own_tab`, `theorem_address_bar_integrity` and
/// `theorem_paint_fits_viewport` rest on.
pub proof fn ml_gpu_paint(s: State, id: nat, bytes: Seq<u8>)
    ensures
        (from_gpu(s, id, bytes).1.len() == 1 && from_gpu(s, id, bytes).1[0] is Paint && find_by_id(s.renderers, id, 0) == Some(0int) && s.renderers.len() > 0)
            ==> {
            let p = from_gpu(s, id, bytes).1[0];
            &&& p->Paint_tab == s.renderers[0].tab
            &&& s.renderers[0].committed
            &&& p->Paint_buffer < ring_size()
            &&& fits(viewport_of(s, s.renderers[0].tab), p->Paint_width, p->Paint_height)
            &&& p->Paint_url == doc_url_of(s.doc_urls, s.renderers[0])
        },
{
    crate::surface_rel::lemma_from_gpu_shape(s, id, bytes);
}

/// The user's input goes to its tab's renderer: what
/// `theorem_input_only_to_own_tab` states.
pub proof fn ml_user_input(s: State, tab: nat, input: UserInput)
    ensures
        find_by_tab(s.renderers, tab, 0) matches Some(i) ==> user_input(s, tab, input).1 == seq![
            Output::ToRenderer { id: s.renderers[i].id, bytes: input_frame(input) },
        ],
{
}

/// The host's viewport goes to its tab's renderer and that renderer's GPU
/// process: what `theorem_viewport_only_to_own_tab` and
/// `theorem_channel_only_own_tab` state of a `Resize`.
pub proof fn ml_resize(s: State, tab: nat, v: Viewport)
    ensures
        find_by_tab(s.renderers, tab, 0) matches Some(i) ==> resize(s, tab, v).1 == seq![
            Output::ToRenderer { id: s.renderers[i].id, bytes: viewport_frame(v) },
            Output::ToGpu { id: s.renderers[i].id, bytes: gpu_viewport_frame(v) },
        ],
{
}

/// Phase-7.md 7.0(g): a renderer whose tab has no viewport (a background
/// tab) shows no notice: what `theorem_not_responding` states of it.
pub proof fn ml_background_no_notice(s: State, id: nat)
    ensures
        find_by_id(s.renderers, id, 0) matches Some(i) && find_viewport(s.viewports, s.renderers[i].tab, 0) == None::<Viewport> ==> renderer_unresponsive(s, id).1.len() == 0,
{
}

// ---------------------------------------------------------------------
// Style sheet fetches (item 5.19).
// ---------------------------------------------------------------------

/// A sub-fetch of renderer `renderer` locked to `lock`, serial 0, started
/// at time 0 and not yet connected.
pub open spec fn ml_subfetch(renderer: nat, lock: clazel_origin::spec::Origin, ended: bool) -> SubFetch {
    SubFetch {
        renderer,
        lock,
        serial: 0,
        request: 0,
        script: false,
        tab: renderer,
        fetch: ml_nav(0x61).fetch,
        hop: 0,
        started: 0,
        partition: crate::domain::Domain::Opaque(0),
        ended,
        api: None,
    }
}

/// Transducer functions under which every URL has the opaque origin 9.
pub open spec fn ml_fetch_cross() -> FetchFns {
    FetchFns {
        urls: clazel_fetch::transducer::spec::UrlFns {
            origin: |u: clazel_url::url::spec::Url| clazel_origin::spec::Origin::Opaque(9nat),
            ..crate::counterexamples::ce_fetch().urls
        },
        ..crate::counterexamples::ce_fetch()
    }
}

/// [`ml_urls_a`], resolving every reference to itself.
pub open spec fn ml_urls_resolving() -> UrlFns {
    UrlFns { resolve: |b: Seq<u32>, i: Seq<u32>| Some(i), ..ml_urls_a() }
}

/// The state of [`ml_state_one`] with the given jar, sub-fetch tables and
/// time (renderer 0, opaque lock 0).
pub open spec fn ml_s_sub(jar: Seq<clazel_cookie::storage::spec::Cookie>, fs: Seq<SubFetch>, cs: Seq<SubCount>, now: int) -> State {
    State { jar, subfetches: fs, subcounts: cs, now, ..ml_state_one() }
}

/// Eight live sub-fetches of renderer 0.
pub open spec fn ml_eight() -> Seq<SubFetch> {
    let f = ml_subfetch(0, clazel_origin::spec::Origin::Opaque(0nat), false);
    seq![f, f, f, f, f, f, f, f]
}

/// 5.0(h): a sub-fetch whose request carries no credentials is given no
/// jar.
pub proof fn ml_uncredentialed_no_jar(fetch: FetchFns, s: State, f: SubFetch)
    requires
        !credentialed(fetch, f.lock, f.fetch.url),
    ensures
        subfetch_jar(fetch, s, f) == Seq::<clazel_cookie::storage::spec::Cookie>::empty(),
{
}

/// A sub-fetch's frames go to its own renderer, after its outputs.
pub proof fn ml_sub_finish_to_owner(fs: Seq<SubFetch>, f: SubFetch, out: Seq<Output>, frames: Seq<u8>)
    ensures
        sub_finish(fs, f, out, Some(frames)).1 == out + seq![Output::ToRenderer { id: f.renderer, bytes: frames }],
{
}

/// A commit ends every sub-fetch of the renderer's document.
pub proof fn ml_end_subfetches_ends(fs: Seq<SubFetch>, id: nat, lock: clazel_origin::spec::Origin, j: int)
    requires
        0 <= j < fs.len(),
        fs[j].renderer == id,
        fs[j].lock == lock,
    ensures
        end_subfetches(fs, id, lock)[j].ended,
{
}

/// A `FetchStyle` past a limit is refused: nothing changes, and the
/// renderer is told `StyleFailed`.
pub proof fn ml_fetch_style_refused(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, request: u64, url: Seq<u8>)
    requires
        live_subfetches(s.subfetches, r.id, r.lock) >= max_subfetches_at_once() || subcount_of(s.subcounts, r.id, r.lock).1 >= max_subfetches_per_document()
            || subcount_of(s.subcounts, r.id, r.lock).0 >= max_subfetch_serial(),
    ensures
        fetch_style(rules, urls, fetch, s, r, request, url) == (s, reply(r, clazel_ipc::message::spec::Message::StyleFailed { request })),
{
}

/// A live sub-fetch past its timeout is dropped from the table by a `Tick`.
pub proof fn ml_sweep_timeout(s: State, f: SubFetch)
    requires
        subfetch_live(s, f),
        s.now >= f.started + subfetch_timeout(),
    ensures
        sweep(s, seq![f]).0.len() == 0,
{
    reveal_with_fuel(sweep, 2);
    assert(seq![f].drop_first() =~= Seq::<SubFetch>::empty());
}

/// A cookie `a=` for host `a`.
pub open spec fn ml_cookie() -> clazel_cookie::storage::spec::Cookie {
    clazel_cookie::storage::spec::Cookie {
        name: seq![0x61u8],
        value: Seq::<u8>::empty(),
        expiry_time: 0,
        domain: clazel_cookie::matching::spec::CanonicalHost { name: seq![0x61u8], is_ip_address: false },
        path: Seq::<u8>::empty(),
        creation_time: 0,
        last_access_time: 0,
        persistent_flag: false,
        host_only_flag: true,
        secure_only_flag: false,
        http_only_flag: false,
        same_site_flag: clazel_cookie::set_cookie::spec::SameSite::None,
    }
}

// ---------------------------------------------------------------------
// The GPU crash policy (item 5.17c).
// ---------------------------------------------------------------------

/// [`ml_gpu_renderer`]'s record.
pub open spec fn ml_rec(software: bool, running: bool, exits: Seq<int>) -> GpuRec {
    GpuRec { id: 1, lock: clazel_origin::spec::Origin::Opaque(1nat), software, running, stopped: false, exits }
}

/// [`ml_gpu_renderer`] alone, committed, its tab not sized, with this GPU
/// record (or none), every-tab bit, sites and time.
pub open spec fn ml_gpu_exit_state(rec: Option<GpuRec>, demoted: bool, sites: Seq<SiteExit>, now: int) -> State {
    State {
        now,
        gpu: GpuState {
            recs: match rec {
                Some(g) => seq![g],
                None => Seq::empty(),
            },
            demoted,
            sites,
        },
        ..ml_gpu_state(true, false)
    }
}

/// The restart in software, or in hardware, of [`ml_gpu_renderer`]'s GPU
/// process, its tab not sized.
pub open spec fn ml_spawn(software: bool) -> Seq<Output> {
    seq![Output::Spawn { id: 1, policy: if software { Policy::GpuSoftware } else { Policy::Gpu } }]
}

/// The `GpuExited` of [`ml_gpu_renderer`]'s GPU process in `s`.
pub open spec fn ml_exit(s: State) -> Seq<Output> {
    gpu_exited(Seq::<clazel_psl::spec::Rule>::empty(), s, 1).1
}

/// Rules 1 and 2, with the numbers written out: a hardware process drawing
/// with two exits recorded is restarted in software if the older is within
/// 300 seconds, in hardware otherwise (what `theorem_gpu_restart_bounded`
/// states).
pub proof fn ml_gpu_rule2(t1: int, t2: int, now: int)
    ensures
        ml_exit(ml_gpu_exit_state(Some(ml_rec(false, true, seq![t1, t2])), false, Seq::empty(), now)) == ml_spawn(now - t2 < 300),
{
    let s = ml_gpu_exit_state(Some(ml_rec(false, true, seq![t1, t2])), false, Seq::empty(), now);
    reveal(Seq::filter);
    assert(other_sites(Seq::<SiteExit>::empty(), crate::domain::Domain::Opaque(1), now) =~= Seq::<SiteExit>::empty());
    assert(gpu_of(s, ml_gpu_renderer(true)) == ml_rec(false, true, seq![t1, t2]));
}

/// Rule 4, with the numbers written out: a software process drawing with
/// two exits recorded stops its tab if the older is within 300 seconds.
pub proof fn ml_gpu_rule4(t1: int, t2: int, now: int)
    ensures
        ml_exit(ml_gpu_exit_state(Some(ml_rec(true, true, seq![t1, t2])), false, Seq::empty(), now)) == (if now - t2 < 300 {
            seq![Output::GpuStopped { tab: 0, url: seq![0x61u32] }]
        } else {
            ml_spawn(true)
        }),
{
    let s = ml_gpu_exit_state(Some(ml_rec(true, true, seq![t1, t2])), false, Seq::empty(), now);
    assert(gpu_of(s, ml_gpu_renderer(true)) == ml_rec(true, true, seq![t1, t2]));
}

/// The refusal: a hardware process (no record) exiting before `GpuReady`
/// puts every tab in software, tells the host, and restarts in software.
pub proof fn ml_gpu_refusal(now: int)
    ensures
        ml_exit(ml_gpu_exit_state(None, false, Seq::empty(), now)) == seq![Output::GpuAllSoftware] + ml_spawn(true),
{
}

/// Two sites other than [`ml_gpu_renderer`]'s, with exits at time 0.
pub open spec fn ml_two_sites() -> Seq<SiteExit> {
    seq![SiteExit { site: crate::domain::Domain::Opaque(7), time: 0 }, SiteExit { site: crate::domain::Domain::Opaque(8), time: 0 }]
}

/// [`ml_gpu_renderer`]'s own site and one other, with exits at time 0.
pub open spec fn ml_own_and_one() -> Seq<SiteExit> {
    seq![SiteExit { site: crate::domain::Domain::Opaque(1), time: 0 }, SiteExit { site: crate::domain::Domain::Opaque(8), time: 0 }]
}

/// A filter of two elements.
pub proof fn ml_filter_two(x: SiteExit, y: SiteExit, p: spec_fn(SiteExit) -> bool)
    ensures
        seq![x, y].filter(p) == (if p(x) { seq![x] } else { Seq::<SiteExit>::empty() }) + (if p(y) { seq![y] } else { Seq::<SiteExit>::empty() }),
{
    reveal(Seq::filter);
    let s = seq![x, y];
    assert(s.drop_last() =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<SiteExit>::empty());
    assert(s.last() == y);
    assert(seq![x].last() == x);
    assert(Seq::<SiteExit>::empty().filter(p) =~= Seq::<SiteExit>::empty());
    assert(seq![x].filter(p) =~= (if p(x) { seq![x] } else { Seq::<SiteExit>::empty() }));
    assert(s.filter(p) =~= (if p(x) { seq![x] } else { Seq::<SiteExit>::empty() }) + (if p(y) { seq![y] } else { Seq::<SiteExit>::empty() }));
}

/// The other sites of two sites at time 0, seen at time 0 from site
/// `Opaque(1)`.
pub proof fn ml_other_sites_two(x: SiteExit, y: SiteExit)
    requires
        x.time == 0 && y.time == 0,
    ensures
        other_sites(seq![x, y], crate::domain::Domain::Opaque(1), 0).len() == (if x.site != crate::domain::Domain::Opaque(1) { 1int } else { 0int }) + (if y.site
            != crate::domain::Domain::Opaque(1) {
            1int
        } else {
            0int
        }),
{
    ml_filter_two(x, y, |e: SiteExit| e.site != crate::domain::Domain::Opaque(1) && within(e.time, 0));
}

/// Rule 3, with the number written out: a hardware exit while two other
/// sites have exits now puts every tab in software.
pub proof fn ml_gpu_rule3()
    ensures
        ml_exit(ml_gpu_exit_state(Some(ml_rec(false, true, Seq::empty())), false, ml_two_sites(), 0)) == seq![Output::GpuAllSoftware] + ml_spawn(true),
{
    let s = ml_gpu_exit_state(Some(ml_rec(false, true, Seq::empty())), false, ml_two_sites(), 0);
    ml_other_sites_two(ml_two_sites()[0], ml_two_sites()[1]);
    assert(ml_two_sites() =~= seq![ml_two_sites()[0], ml_two_sites()[1]]);
    assert(gpu_of(s, ml_gpu_renderer(true)) == ml_rec(false, true, Seq::empty()));
    assert(site_demotes(ml_two_sites(), crate::domain::Domain::Opaque(1), 0));
    assert(ml_exit(s) =~= seq![Output::GpuAllSoftware] + ml_spawn(true));
}

/// Rule 3 counts other sites only: an exit while only the site itself and
/// one other have exits restarts in hardware.
pub proof fn ml_gpu_rule3_own()
    ensures
        ml_exit(ml_gpu_exit_state(Some(ml_rec(false, true, Seq::empty())), false, ml_own_and_one(), 0)) == ml_spawn(false),
{
    let s = ml_gpu_exit_state(Some(ml_rec(false, true, Seq::empty())), false, ml_own_and_one(), 0);
    ml_other_sites_two(ml_own_and_one()[0], ml_own_and_one()[1]);
    assert(ml_own_and_one() =~= seq![ml_own_and_one()[0], ml_own_and_one()[1]]);
    assert(gpu_of(s, ml_gpu_renderer(true)) == ml_rec(false, true, Seq::empty()));
    assert(!site_demotes(ml_own_and_one(), crate::domain::Domain::Opaque(1), 0));
    assert(ml_exit(s) =~= ml_spawn(false));
}

/// [`ml_gpu_state`] sized, committed, with no GPU record: its process has
/// not said `GpuReady`.
pub open spec fn ml_gpu_cold() -> State {
    State { gpu: init_gpu(), ..ml_gpu_state(true, true) }
}

/// Before `GpuReady`, no frame is painted (what
/// `theorem_paint_after_restart` states).
pub proof fn ml_gpu_no_paint_cold(bytes: Seq<u8>)
    ensures
        from_gpu(ml_gpu_cold(), 1, bytes).1.len() == 0 || !(from_gpu(ml_gpu_cold(), 1, bytes).1[0] is Paint),
{
    let s = ml_gpu_cold();
    crate::surface_rel::lemma_from_gpu_shape(s, 1, bytes);
    assert(!gpu_of(s, ml_gpu_renderer(true)).running);
    crate::net_theorems::lemma_closes_of_tab(s.conns, 0);
}

/// After `GpuReady`, a frame that fits is painted.
pub proof fn ml_gpu_ready_paints()
    ensures
        from_gpu(gpu_ready(ml_gpu_cold(), ml_gpu_renderer(true), false), 1, ml_frame_ready(0)).1.len() == 1,
{
    let s = gpu_ready(ml_gpu_cold(), ml_gpu_renderer(true), false);
    crate::gpu_theorems::lemma_gpu_of_with(ml_gpu_cold(), GpuRec { running: true, ..gpu_of(ml_gpu_cold(), ml_gpu_renderer(true)) }, ml_gpu_renderer(true));
    assert(gpu_of(s, ml_gpu_renderer(true)).running);
    assert(decode_gpu_frame(ml_frame_ready(0)) == Some(clazel_ipc::message::spec::Message::FrameReady { buffer: 0, width: 1, height: 1 })) by (compute_only);
}

// ---------------------------------------------------------------------
// Item 7.16: URL updates.
// ---------------------------------------------------------------------

/// URL functions under which a URL resolves to itself and has no origin.
pub open spec fn ml_urls_no_origin() -> UrlFns {
    UrlFns {
        origin_of: |u: Seq<u32>| None::<clazel_origin::spec::Origin>,
        path_of: |u: Seq<u32>| Seq::<u8>::empty(),
        is_javascript: |u: Seq<u32>| false,
        resolve: |b: Seq<u32>, i: Seq<u32>| Some(i),
    }
}

/// URL functions under which a URL resolves to itself and has an opaque
/// origin.
pub open spec fn ml_urls_opaque() -> UrlFns {
    UrlFns {
        origin_of: |u: Seq<u32>| Some(clazel_origin::spec::Origin::Opaque(7nat)),
        path_of: |u: Seq<u32>| Seq::<u8>::empty(),
        is_javascript: |u: Seq<u32>| false,
        resolve: |b: Seq<u32>, i: Seq<u32>| Some(i),
    }
}

/// A state with no renderer whose only document URL is `url`, of renderer 0
/// locked to `lock`.
pub open spec fn ml_doc_state(lock: clazel_origin::spec::Origin, url: Seq<u32>) -> State {
    State { doc_urls: seq![DocUrl { id: 0, lock, url }], ..init_state() }
}

/// What an `UpdateUrl` does to the document URLs: nothing, or one entry,
/// last, under the sender's id and lock, which is a tuple lock and the
/// entry's URL's lock: the core of `theorem_url_update_same_origin`.
pub proof fn ml_update_url_checked(urls: UrlFns, s: State, r: Renderer, url: Seq<u8>)
    ensures
        update_url(urls, s, r, url).0.doc_urls == s.doc_urls || ({
            let ds = update_url(urls, s, r, url).0.doc_urls;
            &&& ds.len() > 0
            &&& r.lock is Tuple
            &&& ds.last().id == r.id
            &&& ds.last().lock == r.lock
            &&& lock_of_url(urls, ds.last().url, r.id) == Some(r.lock)
        }),
{
}

/// [`doc_url_of`] after [`set_doc_url`] for the same renderer is the URL
/// set.
pub proof fn ml_doc_url_set(ds: Seq<DocUrl>, r: Renderer, url: Seq<u32>)
    ensures
        doc_url_of(set_doc_url(ds, r.id, r.lock, url), r) == url,
{
    let f = forget_doc_url(ds, r.id, r.lock);
    assert forall|k: int| 0 <= k < f.len() implies !((#[trigger] f[k]).id == r.id && f[k].lock == r.lock) by {
        assert(f.contains(f[k]));
        clazel_cookie::storage::isolation::lemma_filter_elem(ds, |x: DocUrl| !(x.id == r.id && x.lock == r.lock), f[k]);
    }
    ml_doc_url_push(f, r, DocUrl { id: r.id, lock: r.lock, url });
}

/// [`doc_url_of`] of entries none of which is `r`'s, then one that is.
pub proof fn ml_doc_url_push(f: Seq<DocUrl>, r: Renderer, x: DocUrl)
    requires
        forall|k: int| 0 <= k < f.len() ==> !((#[trigger] f[k]).id == r.id && f[k].lock == r.lock),
        x.id == r.id,
        x.lock == r.lock,
    ensures
        doc_url_of(f.push(x), r) == x.url,
    decreases f.len(),
{
    if f.len() == 0 {
        assert(f.push(x)[0] == x);
    } else {
        let g = f.drop_first();
        assert(f.push(x)[0] == f[0]);
        assert(f.push(x).drop_first() =~= g.push(x));
        assert forall|k: int| 0 <= k < g.len() implies !((#[trigger] g[k]).id == r.id && g[k].lock == r.lock) by {
            assert(g[k] == f[k + 1]);
        }
        ml_doc_url_push(g, r, x);
    }
}

/// A renderer that is not committed may not send `UpdateUrl`: the case
/// `theorem_url_update_same_origin` excludes (its URL is not one it
/// committed).
pub proof fn ml_uncommitted_update_url(r: Renderer, bytes: Seq<u8>)
    requires
        !r.committed,
        decode_renderer_frame(bytes) matches Some(m) && m is UpdateUrl,
    ensures
        accepted_message(r, bytes) is None,
{
}

/// URL functions under which a URL resolves to itself and has the tuple
/// origin `http://a`.
pub open spec fn ml_urls_tuple() -> UrlFns {
    UrlFns {
        origin_of: |u: Seq<u32>| Some(ml_tuple(seq![0x68u32, 0x74, 0x74, 0x70])),
        path_of: |u: Seq<u32>| Seq::<u8>::empty(),
        is_javascript: |u: Seq<u32>| false,
        resolve: |b: Seq<u32>, i: Seq<u32>| Some(i),
    }
}

/// A state with one committed renderer (id 0, tab 0) locked to `http://a`,
/// whose document URL is `b`.
pub open spec fn ml_commit_state() -> State {
    let lock = ml_tuple(seq![0x68u32, 0x74, 0x74, 0x70]);
    State {
        renderers: seq![ml_renderer(0, lock)],
        next_id: 1,
        doc_urls: seq![DocUrl { id: 0, lock, url: seq![0x62u32] }],
        ..init_state()
    }
}

/// A commit to the same renderer forgets its document URL: the new
/// document's URL is the committed one, not the old one's `pushState` URL.
pub proof fn ml_commit_forgets_doc_url(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, doc: Document, i: int, lock: clazel_origin::spec::Origin)
    requires
        0 <= i < s.renderers.len(),
        find_by_tab(s.renderers, tab, 0) == Some(i),
        lock_of_url(urls, url, s.next_id) == Some(lock),
        lock is Tuple,
        lock == s.renderers[i].lock,
    ensures
        navigate_tab(urls, s, tab, url, doc).0.doc_urls == forget_doc_url(s.doc_urls, s.renderers[i].id, lock),
{
}

// ---------------------------------------------------------------------
// Item 7.16: `fetch()` and XHR.
// ---------------------------------------------------------------------

/// A response whose only field is `Access-Control-Allow-Origin: v`.
pub open spec fn ml_acao_response(v: Seq<u8>) -> clazel_http::message::spec::Response {
    clazel_http::message::spec::Response {
        fields: seq![clazel_http::message::spec::FieldLine { name: lit_acao(), value: v }],
        ..ml_response(seq![0x62u8])
    }
}

/// The CORS check fails without `Access-Control-Allow-Origin` (Fetch §4.10
/// step 2).
pub proof fn ml_cors_no_header(origin: Seq<u8>)
    ensures
        !cors_check(ml_response(seq![0x62u8]), origin),
{
}

/// The CORS check fails when `Access-Control-Allow-Origin` is neither `*`
/// nor the request's origin (step 4).
pub proof fn ml_cors_mismatch()
    ensures
        !cors_check(ml_acao_response(seq![0x61u8]), seq![0x62u8]),
{
    let r = ml_acao_response(seq![0x61u8]);
    assert(r.fields.drop_first() =~= Seq::<clazel_http::field::spec::FieldLine>::empty());
    assert(clazel_http::field::spec::field_name_eq(r.fields[0].name, lit_acao()));
    reveal_with_fuel(clazel_http::field::spec::field_values_named, 2);
    assert(clazel_http::field::spec::field_values_named(r.fields, lit_acao()) =~= seq![seq![0x61u8]]);
    assert(seq![0x61u8][0] != lit_star()[0]);
    assert(seq![0x61u8][0] != seq![0x62u8][0]);
}

/// A response the CORS check would pass is still not readable in mode
/// "no-cors" when it is cross-origin: what `theorem_cors_read` rests on.
pub proof fn ml_no_cors_not_readable(lock: clazel_origin::spec::Origin, url: clazel_url::url::spec::Url, response: clazel_http::message::spec::Response)
    requires
        (crate::mutation_lemmas::ml_fetch_cross().urls.origin)(url) != lock,
    ensures
        !api_readable(ml_fetch_cross(), lock, mode_no_cors(), false, url, response),
{
}

/// A response after a cross-origin redirect is not a basic response, even
/// at the lock's origin: in mode "same-origin" it is not readable.
pub proof fn ml_tainted_not_basic(url: clazel_url::url::spec::Url, response: clazel_http::message::spec::Response)
    ensures
        !api_readable(ml_fetch_cross(), clazel_origin::spec::Origin::Opaque(9nat), mode_same_origin(), true, url, response),
{
}

/// A "no-cors" `Fetch` that ends cross-origin gives an opaque response:
/// the renderer never gets its body.
pub proof fn ml_no_cors_opaque(url: clazel_url::url::spec::Url)
    ensures
        api_end(
            ml_fetch_cross(),
            clazel_origin::spec::Origin::Opaque(0nat),
            1,
            mode_no_cors(),
            false,
            seq![clazel_fetch::transducer::spec::Action::Done { url, response: ml_response(seq![0x62u8]) }],
        ) == fetch_opaque_frames(1),
{
    reveal_with_fuel(end_action, 2);
    crate::orb::lemma_orb_allows(ml_response(seq![0x62u8]));
    // ORB allows it: no type, status 200, one byte that sniffs as nothing
    // (step 13).
    assert(clazel_fetch::orb::spec::opaque_response_safelist_check(ml_response(seq![0x62u8])) is Allowed) by (compute_only);
}

/// A cross-origin PDF (`clazel_fetch::orb::examples`), which ORB blocks.
pub open spec fn ml_pdf_response() -> clazel_http::message::spec::Response {
    clazel_fetch::orb::examples::ex_response(200, seq![clazel_fetch::orb::examples::ex_ct_pdf()], clazel_fetch::orb::examples::ex_gif())
}

/// A "no-cors" `Fetch` of a cross-origin response ORB blocks is a network
/// error, not an opaque response.
pub proof fn ml_no_cors_orb_blocks(url: clazel_url::url::spec::Url)
    ensures
        api_end(
            ml_fetch_cross(),
            clazel_origin::spec::Origin::Opaque(0nat),
            1,
            mode_no_cors(),
            false,
            seq![clazel_fetch::transducer::spec::Action::Done { url, response: ml_pdf_response() }],
        ) == fetch_failed_frame(1),
{
    reveal_with_fuel(end_action, 2);
    crate::orb::lemma_orb_allows(ml_pdf_response());
    clazel_fetch::orb::examples::example_pdf_blocked();
}

/// A style sheet fetch whose response is cross-origin and ORB blocks ends
/// in `StyleFailed`, whatever frames the transducer's end gave.
pub proof fn ml_orb_blocks_sheet(url: clazel_url::url::spec::Url, b: Seq<u8>)
    ensures
        orb_end(
            ml_fetch_cross(),
            ml_subfetch(0, clazel_origin::spec::Origin::Opaque(0nat), false),
            ml_subfetch(0, clazel_origin::spec::Origin::Opaque(0nat), false).fetch,
            seq![clazel_fetch::transducer::spec::Action::Done { url, response: ml_pdf_response() }],
            Some(b),
        ) == Some(sub_failed_frame(false, 0)),
{
    reveal_with_fuel(end_action, 2);
    crate::orb::lemma_orb_allows(ml_pdf_response());
    reveal(orb_end);
    clazel_fetch::orb::examples::example_pdf_blocked();
}

/// A response that came back to the lock's origin through a cross-origin
/// redirect (redirect-taint set) is not basic: ORB still checks it.
pub proof fn ml_orb_checks_tainted(url: clazel_url::url::spec::Url, b: Seq<u8>)
    ensures
        orb_end(
            ml_fetch_cross(),
            ml_subfetch(0, clazel_origin::spec::Origin::Opaque(9nat), false),
            FetchState {
                req: clazel_fetch::request::spec::Req { origin_tainted: true, ..ml_subfetch(0, clazel_origin::spec::Origin::Opaque(9nat), false).fetch.req },
                ..ml_subfetch(0, clazel_origin::spec::Origin::Opaque(9nat), false).fetch
            },
            seq![clazel_fetch::transducer::spec::Action::Done { url, response: ml_pdf_response() }],
            Some(b),
        ) == Some(sub_failed_frame(false, 0)),
{
    reveal_with_fuel(end_action, 2);
    crate::orb::lemma_orb_allows(ml_pdf_response());
    reveal(orb_end);
    clazel_fetch::orb::examples::example_pdf_blocked();
}

/// A renderer that is not committed may not send `Fetch`.
pub proof fn ml_uncommitted_fetch(r: Renderer, bytes: Seq<u8>)
    requires
        !r.committed,
        decode_renderer_frame(bytes) matches Some(m) && m is Fetch,
    ensures
        accepted_message(r, bytes) is None,
{
}

/// The kernel drops a page header Fetch forbids from the request it builds.
pub proof fn ml_api_request_drops(r: Renderer, method: Seq<u8>, content_type: Seq<u8>, body: Seq<u8>, mode: u64, name: Seq<u8>, value: Seq<u8>)
    requires
        submit_request(r, method, content_type, body) is Some,
        mode <= mode_no_cors(),
        clazel_fetch::request::spec::author_header_dropped(name),
    ensures
        api_request(r, method, content_type, body, mode, seq![name, value]) is Some,
        api_request(r, method, content_type, body, mode, seq![name, value])->Some_0.headers.len() == 0,
{
    let ts = seq![name, value];
    assert(ts.subrange(2, 2) =~= Seq::<Seq<u8>>::empty());
    reveal_with_fuel(header_pairs, 2);
    let line = clazel_http::field::spec::FieldLine { name, value };
    assert(header_pairs(ts) == Some(seq![line] + Seq::<clazel_http::field::spec::FieldLine>::empty()));
    assert(seq![line] + Seq::<clazel_http::field::spec::FieldLine>::empty() =~= seq![line]);
    reveal(Seq::filter);
    assert(seq![line].drop_last() =~= Seq::<clazel_http::field::spec::FieldLine>::empty());
    assert(clazel_fetch::request::spec::filter_author_headers(seq![line]) =~= Seq::<clazel_http::field::spec::FieldLine>::empty());
}

/// A "same-origin" `Fetch` of a URL of another origin is refused: the state
/// does not change.
pub proof fn ml_same_origin_refused(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    r: Renderer,
    request: u64,
    method: Seq<u8>,
    url: Seq<u8>,
    content_type: Seq<u8>,
    body: Seq<u8>,
    headers: Seq<Seq<u8>>,
    relative: Seq<u32>,
    resolved: Seq<u32>,
    parsed: clazel_url::url::spec::Url,
)
    requires
        clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) == Some(relative),
        (urls.resolve)(r.url, relative) == Some(resolved),
        (fetch.parse)(resolved) == Some(parsed),
        (fetch.urls.origin)(parsed) != r.lock,
    ensures
        fetch_api(rules, urls, fetch, s, r, request, method, url, content_type, body, mode_same_origin(), headers).0 == s,
{
}

} // verus!
