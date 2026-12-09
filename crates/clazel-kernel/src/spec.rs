//! The kernel state machine (phase-2.md item 2.10): `step(State, Event) ->
//! (State, Seq<Output>)`. Nothing here runs; it defines what "correct"
//! means, and item 2.11 proves the isolation theorems about it. Each
//! `// N.` comment is the step number in the cited algorithm.
//!
//! Sources:
//! - phase-2.md 2.10 and 2.11 (our policy: one renderer, one origin; requests
//!   answered from the lock and committed URL only).
//! - HTML Standard, Living Standard, last updated 20 October 2026, read on
//!   23 October 2026 (the multipage pages carry no commit hash):
//!   <https://html.spec.whatwg.org/multipage/dom.html#dom-document-cookie>
//!   (the `cookie` getter and setter, "cookie-averse `Document` object"),
//!   <https://html.spec.whatwg.org/multipage/webstorage.html#the-storage-interface>
//!   (§12.2.1 `length`, `key()`, `getItem()`, `setItem()`, `removeItem()`,
//!   `clear()`), and §12.2.3 (the `localStorage` getter's origin check).
//! - RFC 6265bis §5.7 and §5.8 through `clazel-cookie` (item 2.9), the
//!   message schema through `clazel-ipc` (item 2.3), origins through
//!   `clazel-origin` (item 2.5) and cookie roots through `clazel-psl` (2.4).
//!
//! # What the kernel is
//!
//! A pure function. The host shell (item 2.15) reads a frame from a socket,
//! attaches the id of the renderer *whose socket it was*, calls `step`, writes
//! the outputs and spawns or kills processes. No clock, no I/O: the time
//! comes in as a `Tick`.
//!
//! # Modelling choices
//!
//! Each is a deliberate deviation in form, never in meaning, unless it says
//! it fills a gap or makes a policy choice.
//!
//! - **The URL functions are parameters** ([`UrlFns`]), so the proofs never
//!   unfold the URL parser (item 2.13 instantiates them). `origin_of` is the
//!   plan's URL-to-origin function `spec_fn(Seq<u32>) -> Option<Origin>`
//!   (URL §4.7). The plan names only that one, but the kernel needs two more
//!   facts about a URL string, so there are three: `path_of` (the URL's path
//!   serialization, which cookie matching reads; it is the only part of a
//!   URL the cookie request needs that the origin does not hold) and
//!   `resolve` (the URL parser with a base, for a renderer's `Navigate`).
//!   Every theorem quantifies over all three.
//! - **Opaque origins get the renderer's id.** A URL with an opaque origin
//!   is committed with the lock `Origin::Opaque(id)`, `id` the id of the
//!   renderer it is committed in ([`lock_of_origin`]); whatever opaque id
//!   `origin_of` returned is ignored. This is how the kernel passes the
//!   `fresh` of `clazel_origin::spec::url_origin` (it allocates distinct
//!   ids, and a renderer's id is never reused). Hence an opaque-origin
//!   renderer is its own domain ([`crate::domain::domain_of_lock`]).
//! - **A tuple origin must be able to hold cookies to be a lock.** The lock
//!   of a URL whose origin is a tuple needs a null domain and a host that
//!   canonicalizes (RFC 6265bis §5.1.2) to a non-empty name
//!   ([`valid_tuple_origin`]); otherwise the URL is refused (an `OpenTab` or
//!   `NavigateTab` is ignored, a renderer's `Navigate` gets
//!   [`error_bad_url`]). Every tuple origin of a parsed `http`, `https`,
//!   `ws`, `wss` or `ftp` URL qualifies, so no real URL is refused; the
//!   condition lets the cookie root partition the locks.
//! - **Tabs and ids.** A tab id is the id of the first renderer of the tab
//!   and never changes when the tab navigates to another origin (the new
//!   renderer takes the tab). Ids come from one counter, `next_id`, and are
//!   never reused. When a renderer exits, its tab is closed.
//! - **Same-origin navigation keeps the renderer.** The plan's rule is that
//!   a navigation to a *different* origin always spawns a new renderer and
//!   kills the old one. To the *same* tuple origin, the kernel sends a new
//!   `Commit` to the same renderer and updates its committed URL. A
//!   navigation to an opaque-origin URL always spawns (each opaque origin is
//!   new).
//! - **A committed document (phase-4.md item 4.12).** A document reaches its
//!   renderer as one `ToRenderer` whose bytes are several whole frames, in
//!   order: `Commit { url, content type, kind }`, zero or more `Body` frames
//!   whose bytes concatenate to the document's body, and `BodyEnd`
//!   ([`commit_frames`]; each `Body` holds at most `max_body_chunk` octets,
//!   so every frame is within `MAX_FRAME`). A stream socket carries the same
//!   octets whether they are one write or several, so this is the plan's
//!   "`Commit`, zero or more `Body` frames, `BodyEnd`" as one output, which
//!   keeps every statement about whom an output is for unchanged.
//!   [`Document`] is what is committed: the body of a fetch is a document of
//!   kind 0 whose content type is the response's combined `Content-Type`
//!   field value (RFC 9110 §5.2, through `clazel-http`; the kernel does not
//!   parse the type, the renderer does), or empty if it has none.
//! - **Where a script comes from.** Phase 2 renderers run scripted
//!   operations (the demo of item 2.16 and the WPT `cookies/` rows), which
//!   stay until Phase 7 replaces them with JavaScript. `OpenTab` carries the
//!   script, since it is what the user does: `OpenTab(url, Some(script))`
//!   commits the URL at once with the script as a document of kind 1 (a user
//!   script, with no content type). `OpenTab(url, None)` is the browser's
//!   ordinary new tab: it spawns the tab's renderer, not yet committed, and
//!   starts the fetch of the URL ([`begin_navigation`]), whose body is then
//!   committed as a document of kind 0. Every other document is the body of
//!   a fetch (item 3.7, below). Nothing a renderer or the user sends reaches
//!   the body of a navigation: that is what keeps a navigation from another
//!   domain from carrying anything into the new renderer except the resolved
//!   URL (item 2.11's declassification allows only that).
//! - **A renderer is committed once its first document is.** Its record
//!   holds whether it is ([`Renderer::committed`]); until then its `url` is
//!   the URL it is navigating to, not one it committed. Only a committed
//!   renderer may send `Display` (and, item 5.18, `Title`).
//! - **What the user sees (phase-4.md item 4.12).** A committed renderer's
//!   `Display { title, text, links }` becomes the output `Show { tab, url,
//!   title, text, links }`, where `tab` is the sender's tab and `url` the
//!   sender's committed URL (item 7.16: its document's URL, which an
//!   accepted `UpdateUrl` may have set to a URL of the same origin), both
//!   from the kernel's state, never from the `Display` message: the address
//!   line is the kernel's. It has no other effect. A
//!   `Display` from a renderer that is not committed is a message the
//!   renderer may not send, and is treated as every such frame is (below):
//!   the sender is killed. A `Display` over `MAX_FRAME` never reaches `step`
//!   (the host shell turns it into `RendererExited`).
//! - **A renderer's `Navigate` is a `NavigateTab`.** The kernel decodes the
//!   URL as UTF-8, resolves it against the renderer's committed URL (the
//!   `resolve` function) and then does exactly `NavigateTab(its tab,
//!   resolved)` ([`begin_navigation`] is literally the function both call).
//!   The only difference is the error reply to the sender when the URL
//!   cannot be decoded, resolved or locked.
//! - **A navigation is a fetch, and the kernel steps it (item 3.7).**
//!   `NavigateTab` and a renderer's `Navigate` do not commit: they start a
//!   fetch ([`begin_navigation`]). The tab's renderer records a
//!   [`Navigation`] ([`Renderer::pending`]): the URL it is navigating to and
//!   the state of item 3.6's transducer (`clazel_fetch::transducer::spec`),
//!   started at that URL. The kernel itself steps the transducer, so every
//!   byte on the wire is produced by this function; the network shell is a
//!   pipe: it carries out `Connect`, `Send` and `Close` and reports what
//!   happened as `Net { conn, input }`, `input` being the transducer's
//!   `Connected`, `Bytes`, `Closed` or `Error`. The transducer is a parameter
//!   ([`FetchFns`]: its `HttpFns` and `UrlFns`, and the URL parser that turns
//!   a navigation URL into the transducer's [`clazel_url::url::spec::Url`]),
//!   as [`UrlFns`] is; every theorem holds for every one, as those of
//!   `clazel-fetch` do, and the shipped kernel instantiates it with the real
//!   parsers (`clazel_fetch::transducer::real`).
//! - **Connections are kernel state ([`Connection`]).** A connection has an
//!   id the kernel allocates from its own counter ([`State::next_conn`],
//!   never reused), the tab whose fetch opened it (its owner: the only tab
//!   its events and outputs ever concern), the [`Endpoint`] it connects to
//!   and a **partition key**, the [`Domain`] of the renderer that started the
//!   navigation (the domain of the tab's renderer when [`begin_navigation`]
//!   ran). The key is recorded so that pooling, HTTP/1.1 keep-alive, HTTP/2
//!   multiplexing and coalescing can later choose a connection only within
//!   one domain, which is what keeps noninterference between domains
//!   tractable. Today each transducer `Connect` opens a new connection,
//!   carrying one request with `Connection: close`; which connection a
//!   `Connect` uses is one function, [`choose_connection`], and it is the
//!   decision a later item changes (always `None` now: a new connection).
//!   A connection ends when the transducer asks for its `Close`, when the
//!   shell reports it `Closed` or failed (`Error`), when its navigation ends (`Done` or `Fail`: whatever is left of the tab's
//!   connections is closed with it), when the navigation is replaced by
//!   another, or when its renderer exits or is killed; every `Connect` is
//!   matched by a `Close` once its tab's navigation is over. A `Close` for
//!   a connection the peer has already closed is harmless to the shell.
//! - **A `Net` event is attributed to the connection's tab ([`net`]).**
//!   The tab is the connection's owner, as a frame is attributed to the
//!   renderer of its socket. A `Net` for a connection the kernel does not
//!   know (never opened, or closed since), or whose tab is not navigating, is
//!   ignored in full: no state change, no output, no cookie stored (a cancelled
//!   fetch has no effect, as a stale answer had none). Otherwise the kernel
//!   (1) steps the transducer of the tab's navigation with the kernel's jar and
//!   `now`; (2) applies the jar operations it returns to the jar, in order
//!   ([`apply_net_ops`]): `Retrieved` is `jar_after_retrieval`, `Stored` is RFC
//!   6265bis §5.7 storage kept behind [`store_allowed`]; (3) maps the actions to
//!   outputs on the connections ([`carry_out`]): `Connect` to a connection
//!   ([`open_connection`]) and `Connect` output, `Send` to `Send` on the
//!   connection the event is about, `Close` to `Close` of it; (4) on `Done`
//!   the navigation commits: the final URL is serialized by `clazel-url`'s
//!   URL serializer, must be a string of Unicode scalar values with a lock
//!   (else [`error_bad_url`]), and the tab's renderer commits it with the
//!   response's body as the script ([`navigate_tab`]); on `Fail` the tab's
//!   renderer gets [`error_fetch`] and stays (`fail_navigation`). A redirect
//!   lands wherever the server says: the navigation is the one the user made,
//!   and its final URL is the kernel's to lock (item 2.11 treats a `Navigate`
//!   that resolves as one the user made; a redirect is the same). Starting a
//!   navigation on a tab that is already navigating closes the old
//!   navigation's connections (the replaced fetch has no effect).
//!   A navigation URL the fetch's parser rejects, though it has a lock, fails
//!   at once with [`error_bad_url`] (the real parser rejects exactly those
//!   `origin_of` rejects); one the transducer does not fetch (`start` gives
//!   `Fail(NotFetched)`, e.g. `ftp:`) fails with [`error_fetch`].
//! - **The network is outside every renderer domain.** What a `Net` event
//!   carries came from a server. A server can echo the cookies it receives
//!   into a body, and a redirect can hand that body, or a `Location`, to the
//!   tab of another site: that is how the web behaves, not a flow through the
//!   kernel, and no theorem here says otherwise. What the kernel proves is
//!   that the only part of the wire derived from the jar is the `Cookie`
//!   field of the request, and that field is §5.8's cookie-string for that
//!   request (`wire_cookies_statement`, from item 3.6's `theorem_wire_cookies`);
//!   and that the shell is never given the jar. The noninterference theorem
//!   treats a `Net` event as an input that belongs to no renderer domain (it
//!   is kept in every observer's purge, see `domain.rs`).
//! - **A response's cookies are stored unless the host is a public suffix
//!   ([`store_allowed`]).** A `Set-Cookie` line whose request host is a
//!   public suffix (or has no host) is not stored, as a document on such a
//!   host is cookie-averse (below): RFC 6265bis step 9 would store a
//!   host-only cookie for the suffix itself, and step 16 then reads across
//!   cookie roots. With this choice `jar_no_public_suffix` holds of every
//!   jar the kernel makes, whatever the fetch returns.
//! - **Requests are answered from the lock and the committed URL only.**
//!   The request URL of a cookie call is built from the lock's scheme and
//!   host and the committed URL's path ([`request_url_of`]), and the
//!   request context is `NonHttp` with the lock as both "site for cookies"
//!   and "top-level origin" (the document is a top-level document, §5.2.1).
//!   Nothing in the message other than the cookie string or the storage
//!   arguments is read.
//! - **`document.cookie` and opaque origins.** HTML says: "if the document
//!   is a cookie-averse `Document` object" (its URL's scheme is not an
//!   HTTP(S) scheme), the getter returns the empty string and the setter does
//!   nothing; "Otherwise, if the `Document`'s origin is an opaque origin"
//!   both throw a "SecurityError". The kernel does not hold the document's
//!   URL scheme for an opaque-origin document, but a URL has an opaque origin
//!   only when its scheme is not `http` or `https` (URL §4.7: `file:`,
//!   `blob:` without an http(s) path, and every non-special scheme; a special
//!   URL with no host does not come out of the URL parser), and such a
//!   document is cookie-averse. So [`cookie_averse`] is "the lock is not a
//!   tuple origin with scheme `http` or `https`" (this also covers the tuple
//!   origins of `ws`, `wss` and `ftp`), the SecurityError branch is never
//!   reached, and an opaque origin gets the empty string, or nothing on a
//!   set, as the plan says. The browsing-context-null condition does not
//!   arise (every renderer has a document).
//! - **A document on a public-suffix host is cookie-averse (item 2.11).**
//!   If the lock's host is itself a public suffix (`co.uk`, `github.io`; per
//!   `clazel-psl` with the same `rules`; an IP address is not one), the
//!   getter returns the empty string and the setter does nothing, as
//!   [`cookie_averse`] says. HTML has no such condition; Chrome and Firefox
//!   behave this way. It is a deliberate choice that closes a flow RFC
//!   6265bis itself has: step 9 lets a request to a public-suffix host set a
//!   host-only cookie, and step 16 ("Leave Secure Cookies Alone") scans the
//!   whole jar for a secure cookie whose domain domain-matches the new
//!   cookie's domain or conversely, which crosses cookie roots when one is a
//!   public suffix (`example_public_suffix_overlay_crosses_roots`). With this
//!   choice no cookie with a public-suffix domain is ever created
//!   (`jar_no_public_suffix`, part of `kernel_wf`), so that scan never
//!   crosses a root.
//! - **Cookie calls** are `clazel_cookie::storage::spec::retrieve_cookie_string`
//!   and `jar_after_retrieval` (the getter, "the cookie-string for the
//!   document's URL for a "non-HTTP" API", decoded as UTF-8: the cookie
//!   string is octets and is sent as the text of a `CookieValue`), and
//!   `store_a_set_cookie_string` (the setter, "act as it would when
//!   receiving a set-cookie-string for the document's URL via a "non-HTTP"
//!   API"). The setter has no reply. The Public Suffix List is a parameter
//!   `rules`, as in `clazel-cookie`.
//! - **localStorage** (HTML §12.2.1) is a map from a lock to an ordered list
//!   of key and value pairs ([`StorageEntry`]): the Storage object's map is
//!   an ordered map, `setItem` on an existing key keeps its position, a new
//!   key goes last, and `key(n)` is the n-th key. Only tuple origins have a
//!   map (an opaque-origin renderer gets [`error_security`], as the
//!   `localStorage` getter throws a "SecurityError"); a lock with an empty
//!   map is not in the `Map` ([`set_storage`]), so equal storage is equal
//!   maps. Strings are the UTF-8 octets of the DOMStrings, so equality is
//!   octet equality (the schema's text is valid UTF-8). "If value cannot be
//!   stored, then throw a QuotaExceededError": a map may hold at most
//!   [`max_storage_size`] octets of keys and values together
//!   (HTML's "5 MB" suggestion, in octets), and a `setItem` past it gets
//!   [`error_quota`]. The limit is per origin, so no origin can fill
//!   another's. `setItem`, `removeItem` and `clear` have no reply on
//!   success.
//! - **Storage events are not modelled.** The "broadcast" steps queue a
//!   `storage` event at other documents' global objects with the same
//!   storage type, which would make the kernel send a renderer something it
//!   did not ask for. No renderer receives anything it did not ask for. (A
//!   `Commit` goes to the renderer the user's action or its own `Navigate`
//!   created.)
//! - **Frames.** `FromRenderer`'s bytes are one whole frame (4-byte length,
//!   then one CBOR item), decoded by `clazel_ipc::message::spec::decode_framed`;
//!   a frame over `MAX_FRAME` never reaches `step` (the host shell turns it
//!   into `RendererExited`, item 2.15), and if one did, it would not decode.
//!   Every `ToRenderer` is whole frames ([`reply_frame`], or the frames of a
//!   committed document). A message that cannot be sent (a reply whose text
//!   is not UTF-8, or one over the frame limit) is replaced by
//!   [`error_encode`]; the fallback is itself always encodable, and the
//!   frames of a document never need it (`theorem_body_is_the_response`).
//! - **Malformed input.** Every defined result depends only on the sender's
//!   own record, the sender's domain's state and the message:
//!   - an id that names no renderer: no state change, no output;
//!   - a frame that does not decode to a message, or that decodes to a
//!     message a renderer may not send (`Commit`, `Body`, `BodyEnd`,
//!     `CookieValue`, `StorageValue`, `StorageLengthValue`, `Error`, item
//!     5.18's GPU and kernel messages, and `Display` or `Title` before the
//!     renderer is committed, [`accepted_message`]):
//!     the sender is killed, `Kill(id)` and its record is removed (a
//!     protocol violation is not recoverable; the host kills the process).
//!     The tab is closed;
//!   - a message that decodes but cannot be served (a `Navigate` URL that
//!     fails, a quota, an opaque `localStorage`): an `Error` reply to the
//!     sender with a code.
//! - **Commit goes to the new renderer.** A `Navigate` that spawns a
//!   renderer produces `ToRenderer(new id, Commit)` in the same step. So the
//!   outputs of a `FromRenderer(r, _)` event are addressed to `r`, or to the
//!   renderer spawned in that step (the one with id `next_id` of the state
//!   before). Item 2.11's `theorem_reply_only_to_sender` is stated with that
//!   exception; the plan's text said "only for r".
//! - **Time.** `Tick(time)` sets the time to the later of `time` and the
//!   current time (time never goes backwards) and evicts the expired cookies
//!   ([`clazel_cookie::storage::spec::evict_expired`], which depends on
//!   time only). Every cookie call takes the current time from the state.
//! - **Renderer ids never appear in a byte sent to a renderer.** The
//!   messages built here (`Commit`, `Body`, `BodyEnd`, `CookieValue`,
//!   `StorageValue`, `StorageLengthValue`, `Error`) have no id field (the
//!   schema rule of item 2.3), and their fields are the committed URL, the
//!   document's content type and body (inputs of the user or of the sender's
//!   own navigation), cookie strings and storage values (of the sender's own
//!   domain) and constant codes.
//! - **A spawn names a policy.** `Spawn(id, policy)` carries [`Policy`]:
//!   the renderer sandbox of item 2.14, or (item 5.18) the GPU process's
//!   sandbox of item 5.21a; the host maps it to the platform's policy.
//!
//! # Surfaces, viewports and input (phase-5.md item 5.18)
//!
//! Item 5.18 as decided under 5.0 on 2026-11-09: the new path (the GPU
//! process, `FrameReady`, `Paint`) is added **beside** `Display` and `Show`,
//! which are unchanged until item 5.26 deletes them. The kernel decides who
//! may draw, for which tab, under which URL; it carries no pixels and no
//! display lists, and sees only buffer ids and sizes.
//!
//! - **One GPU process per renderer, named by the renderer's id.** Every
//!   `Spawn { id, policy: Renderer }` is preceded, in the same step, by
//!   `Spawn { id, policy: Gpu }`: start the GPU process paired with renderer
//!   `id`. The host creates the socket pair the renderer's lists travel on
//!   when it starts the GPU process and gives the renderer the other end when
//!   it starts the renderer, so the pairing is fixed at spawn: the list
//!   channel is inherited, and the renderer's sandbox has no `recvmsg` to be
//!   handed one later. So the GPU process is started with the tab's first
//!   renderer, before that renderer's first commit (the item says "with the
//!   tab's first committed renderer"; it cannot be later, for that reason),
//!   is kept by a same-origin navigation (which keeps the renderer) and is
//!   replaced with the renderer by a cross-origin one. The host attaches the
//!   renderer's id to each frame read from a GPU process's socket
//!   ([`Event::FromGpu`]), never from the frame; `Kill { id }` ends the
//!   renderer and its GPU process together. Renderer ids are never reused,
//!   so a frame from a replaced GPU process names no renderer and is
//!   dropped: an old site's frame is never shown under a new URL.
//! - **The kernel pairs; the host's mode starts.** The kernel always names
//!   the pair. Until the window exists (items 5.20, 5.21 to 5.23), the host
//!   runs in its text mode, starts no GPU process and passes no list socket,
//!   and a renderer without one sends `Display`, as today (the decision's
//!   "a renderer with a paired GPU process (`Spawn` says) sends lists; one
//!   without sends `Display`"). No theorem assumes the GPU process exists,
//!   behaves, or was started: without it, no `FromGpu` event arrives and no
//!   `Paint` is given.
//! - **A viewport per tab** ([`TabViewport`], [`State::viewports`]), set by
//!   the host's [`Event::Resize`] and kept across navigations: the tab's
//!   renderer gets `Viewport` and its GPU process `GpuViewport`, and a
//!   renderer that replaces it on a cross-origin navigation gets both before
//!   its `Commit`. A tab the host never sized has no viewport
//!   ([`no_viewport`]: 0 by 0), so nothing but an empty frame fits it. The
//!   host is trusted with `scale` (1 or 2), which the kernel forwards.
//! - **A title per renderer** ([`Titled`], [`State::titles`]), set by its
//!   `Title` (only once it is committed, as for `Display`) and forgotten when
//!   the renderer is killed, exits or is replaced. Each entry carries the
//!   renderer's lock beside its id and is read only by the renderer with
//!   that id and that lock ([`title_of`]): a title is then visibly one
//!   domain's (item 2.11's noninterference compares only the entries of the
//!   observer's domain), with no invariant needed to show that a fresh
//!   renderer finds no stale entry. A same-origin navigation keeps the
//!   renderer and its title until it sends the new document's `Title`.
//! - **`Paint`.** A `FrameReady { buffer, width, height }` from the GPU
//!   process of renderer `id` ([`from_gpu`]) gives `Paint { tab, url, title,
//!   buffer, width, height }`, with `tab`, `url` and `title` the renderer's
//!   (the URL its document's, item 7.16) from the kernel's state, never from the message, when the renderer is
//!   committed, `buffer` is an id of the ring ([`ring_size`]) and the frame
//!   fits the tab's viewport. A frame before the renderer's first commit, a
//!   buffer outside the ring, a frame that does not decode, or a renderer's
//!   message on a GPU socket is a disallowed frame under item 2.10's rules:
//!   the renderer and its GPU process are killed and the tab closed
//!   ([`kill_renderer`]). **One deviation from the item's "anything else is
//!   a disallowed frame":** a frame larger than the viewport is dropped
//!   (no state change, no output), not a kill, because the host can shrink
//!   the viewport (`Resize`, then `GpuViewport`) while a frame drawn at the
//!   old size is on its way, and a resize must not close tabs. Either way
//!   no `Paint` exceeds the viewport (`theorem_paint_fits_viewport`).
//!   `GpuReady` and `GpuRefused` are accepted and change nothing until item
//!   5.17c gives them meaning. Within one site, a compromised GPU process
//!   could show a stale frame under a newer same-origin URL, which gains
//!   nothing the site's own renderer could not draw (listed in the item).
//! - **The ring** is [`ring_size`] = 3 buffers per GPU process (one shown,
//!   one being drawn, one spare: triple buffering), with ids 0 to 2. The
//!   host allocates it per GPU process (items 5.21, 5.22); the kernel checks
//!   only the id.
//! - **Input** ([`Event::Input`]): the host's event on a tab's content area
//!   becomes one `ToRenderer` of `Input` to that tab's renderer, and nothing
//!   else; the kernel does not read it. A click becomes a navigation only by
//!   the renderer's own `Navigate`, which item 2.11 already treats as the
//!   user's; a scroll is the renderer's to apply (it keeps the offset and
//!   sends a new list).
//! - **What the kernel no longer proves**, because it does not see the
//!   bytes: that a buffer's size matches the `FrameReady`, and that its
//!   pixels are the ones the renderer's list asked for. The compositor and
//!   the child window bound the first (items 5.21 to 5.23); the second only
//!   ever concerns one tab's own drawing.

//!
//! # Style sheet fetches (phase-5.md item 5.19)
//!
//! - **A committed renderer's `FetchStyle { request, url }`** is resolved
//!   against its committed URL (the URL parser with a base, as `Navigate`)
//!   and parsed (`FetchFns::parse`), and runs as a fetch of item 3.6's
//!   transducer, the one navigations use ([`fetch_style`]). Fetch's request
//!   for a `<link rel=stylesheet>` without `crossorigin` (destination
//!   "style", mode "no-cors") differs from a navigation's in what the
//!   transducer does not model (destination, `Sec-Fetch-*`, CORS, which
//!   "no-cors" does not check) and in its credentials (below); the
//!   transducer's request and redirect rules are used as they are, and its
//!   cookie request context stays a navigation's (listed: for a
//!   credentialed request, which is same-origin with the document, it is
//!   same-site either way). A `FetchStyle` before the renderer's first commit
//!   is a disallowed frame (killed), as `Display` and `Title` are.
//! - **The answer**: `StyleResponse { request, content type }`, `StyleBody`
//!   frames and `StyleEnd` as one write, or `StyleFailed { request }`, to the
//!   renderer that asked, under the renderer's own `request` id. A
//!   `FetchStyle` is refused with `StyleFailed` (nothing started) when the
//!   renderer has [`max_subfetches_at_once`] (8) in flight, has started
//!   [`max_subfetches_per_document`] (64) since its last commit, or has used
//!   [`max_subfetch_serial`] serial numbers; or when the URL does not decode,
//!   resolve or parse. The renderer's `request` ids are its own: the kernel
//!   does not require them to be distinct, and answers each fetch under the
//!   id it was asked with.
//! - **Credentials per 5.0(h), per hop** ([`credentialed`]): a request whose
//!   URL is same-origin with the renderer's lock (its origin is the lock, and
//!   its cookie host the lock's host) is given the kernel's jar, so it
//!   carries the jar's cookies, and its jar operations (retrieval's update,
//!   `Set-Cookie` storage) are applied; any other request is given an empty
//!   jar, so it carries no `Cookie` field, and its operations are dropped.
//!   Fetch's "no-cors" with credentials "include" would send cookies
//!   cross-origin too; 5.0(h) chose not to (listed). Each hop of a redirect
//!   decides for itself, from the transducer's current URL.
//! - **Sub-fetch state is per renderer and lock-tagged**
//!   ([`State::subfetches`], [`State::subcounts`]), as 5.18's titles are:
//!   entries carry the renderer's id and lock, so noninterference compares
//!   only the observer's entries. A sub-fetch records its tab and its
//!   partition key (the renderer's domain): its connections are its tab's,
//!   keyed by its domain, and every connection is new (`Connection: close`
//!   is one request per connection).
//! - **Script fetches (phase-7.md item 7.16).** A committed renderer's
//!   `FetchScript { request, url }` is exactly a `FetchStyle` in what the
//!   kernel does ([`fetch_sub`] is the one function both call, with
//!   `script` false and true): the same resolution against the committed
//!   URL, the same transducer, limits, credentials (7.0(c) S1: Fetch's
//!   defaults, same-origin requests carry cookies, cross-origin ones carry
//!   none) and tables (a script fetch is a [`SubFetch`] with `script` set,
//!   so it shares a renderer's limits with its style sheet fetches). The
//!   request is a classic script's without `crossorigin` (destination
//!   "script", mode "no-cors"): `GET` of the resolved URL with no header,
//!   body or option of the renderer's. What differs is the answer, which is
//!   `ScriptResponse { request, content type }`, `ScriptBody` frames and
//!   `ScriptEnd`, or `ScriptFailed { request }` ([`script_frames`],
//!   [`script_failed_frame`]), so that a renderer cannot read a script's
//!   bytes as a sheet's. A `FetchScript` before the renderer's first commit
//!   is a disallowed frame (killed), as `FetchStyle` is.
//! - **Opaque-response blocking (item 7.16, 7.0(c) S1).** A style sheet or
//!   script fetch is "no-cors", so a response that is not basic (its final
//!   URL is not of the lock's origin, or a redirect left the origin:
//!   [`basic_response`]) has response tainting "opaque", and Fetch's HTTP
//!   fetch step 4 runs ORB's opaque-response-safelist check on it
//!   (`clazel_fetch::orb`). A response the check does not allow
//!   ([`crate::orb::orb_allows`]) is a network error: the renderer gets `StyleFailed`
//!   or `ScriptFailed` instead of the response ([`orb_end`]). Two choices,
//!   both in the blocking direction (listed): the check's last step
//!   ("determine if response is JavaScript and not JSON", which parses the
//!   whole body as a script) is not run, and a response that reaches it is
//!   blocked; and the check is also run on a final response with a redirect
//!   status (a 3xx without `Location`), which Fetch exempts.
//! - **Sub-fetch connections are named `(renderer, serial, hop)`**, not by
//!   [`State::next_conn`]: the outputs are `SubConnect`, `SubSend` and
//!   `SubClose`, and the shell reports with [`Event::SubNet`]. The serial is
//!   the renderer's own count of sub-fetches and the hop counts its
//!   `Connect`s, so no number is shared between domains (a counter shared by
//!   all renderers would let one domain's sub-fetches change another's
//!   connection ids, a channel the noninterference theorem would not allow).
//!   A report on anything but the current connection of a live sub-fetch is
//!   ignored in full.
//! - **A navigation ends the old document's sub-fetches.** A commit to the
//!   same renderer marks its sub-fetches ended and starts a new per-document
//!   count; a renderer replaced, killed or exited is not live. An ended or
//!   dead sub-fetch changes nothing and sends nothing from then on; the next
//!   `Tick` closes its connection and drops it ([`sweep`]). The host gives
//!   the kernel a `Tick` before every event, so that is at once.
//! - **A `Tick` fails a sub-fetch** that started [`subfetch_timeout`] (60)
//!   seconds ago or more: `StyleFailed`, its connection closed.
//!
//! # `fetch()` and XHR (phase-7.md item 7.16)
//!
//! Sources: the Fetch Standard at the commit `clazel_fetch::transducer::spec`
//! pins (`59afe349913d56898c947576216f1c2579308be7`): §2.2.2 (CORS-safelisted
//! request-headers, CORS-unsafe request-header bytes, forbidden
//! request-headers), §2.2.6 (opaque filtered responses), §4.1 main fetch
//! (steps 12 and 14), §4.4 HTTP fetch step 4.4 and §4.10 CORS check; and
//! opaque-response blocking ([`crate::orb::orb_allows`]) as `clazel_fetch::orb` pins it.
//!
//! - **`Fetch` is a sub-fetch** ([`fetch_api`]): a committed renderer's
//!   request runs as a [`SubFetch`] with `api` set to its mode, so it shares
//!   the sub-fetch limits, tables, connections (`Sub*` outputs and
//!   `SubNet`), timeout and credentials rule (5.0(h): cookies only on hops
//!   whose URL is the lock's origin, which is credentials mode
//!   "same-origin"; "include" is not offered, listed). A `Fetch` before the
//!   renderer's first commit is a disallowed frame (killed).
//! - **The request** ([`api_request`]) is `GET` without a body or `POST`
//!   with one (other methods are refused: they need a preflight in mode
//!   "cors" and are not built by `clazel-fetch`; listed), the page's headers
//!   without those Fetch forbids and those the client sets itself
//!   (`clazel_fetch::request::spec::filter_author_headers`), the
//!   renderer's lock as its origin, and `Origin` on every request in mode
//!   "cors".
//! - **No preflight.** A request whose URL is not the lock's origin is
//!   refused in mode "same-origin", and in modes "cors" and "no-cors" when
//!   it would need a CORS preflight (a page header, or a body type that is
//!   not safelisted: [`needs_no_preflight`]). A redirect away from the
//!   origin drops the page's headers (`clazel_fetch`'s `next_req`). The one
//!   gap: a same-origin `POST` with a non-safelisted type that its own
//!   origin's server redirects (307 or 308) to another origin keeps its
//!   body and type there without a preflight (listed).
//! - **The answer** ([`api_end`]): a basic response (final URL of the lock's
//!   origin, no cross-origin hop) or, in mode "cors", one that passed the
//!   CORS check ([`cors_check`], against `*` or the byte-serialized request
//!   origin, `null` after a cross-origin hop) is `FetchResponse { status,
//!   content type }`, `FetchBody` frames and `FetchEnd`; in mode "no-cors"
//!   anything else is an opaque filtered response (status 0, no body) if
//!   ORB allows it ([`crate::orb::orb_allows`], as for scripts above) and `FetchFailed`
//!   if not; in the other modes anything else, and every `Fail`, is
//!   `FetchFailed`. A "no-cors" `Fetch` never gives the renderer a
//!   cross-origin body; ORB decides only whether it learns of one.
//! - **What the renderer learns of a readable response** is its status, its
//!   combined `Content-Type` and its body; not its other headers, its final
//!   URL or its type (listed).
//!
//! # URL updates (phase-7.md item 7.16)
//!
//! - **`UpdateUrl { replace, url }`** is `history.pushState` and
//!   `history.replaceState` ([`update_url`]). The renderer runs HTML's
//!   steps itself (it holds the document and throws the "SecurityError");
//!   the kernel decides only what the address bar shows. It accepts the URL
//!   when it decodes, resolves against the committed URL (as `Navigate`'s
//!   does) and has the renderer's lock as its origin, and the lock is a tuple
//!   origin; then the document's URL is the resolved one. Anything else
//!   changes nothing. An `UpdateUrl` before the renderer's first commit is a
//!   disallowed frame (killed), as `Display` is. It has no reply.
//! - **The document's URL is a lock-tagged table** ([`DocUrl`],
//!   [`State::doc_urls`]), as 5.18's titles are, not the renderer's `url`,
//!   which stays the URL last committed. An entry carries the renderer's id
//!   and lock and is read only by that pair ([`doc_url_of`]), so another
//!   domain's `UpdateUrl` changes only an entry under its own lock and the
//!   noninterference relation compares only the observer's entries. A commit
//!   to the same renderer forgets its entry (the new document's URL is the
//!   committed one); a renderer replaced, killed or exited leaves its entry,
//!   never read again because ids are not reused (the table grows by at
//!   most one entry per renderer that ever had an update, as the GPU
//!   records do).
//! - **What reads it**: the URL of a `Show` and of a `Paint`, the address
//!   bar. Not the base the kernel resolves a renderer's URLs against
//!   (`Navigate`, `Submit`, `FetchStyle`, `FetchScript`, `UpdateUrl`), and not
//!   the path of `document.cookie`'s request URL ([`request_url_of`]): both
//!   stay the committed URL (a deviation; the renderer resolves the URLs a
//!   page writes against its document's URL and sends them absolute, so the
//!   base matters only for a renderer that sends relative ones, and a
//!   `document.cookie` after a `pushState` to another path matches cookies
//!   by the committed path, listed).
//! - **HTML's rewrite rule is wider than the kernel's check** ("can have its
//!   URL rewritten", HTML §7.2.5: the same scheme, username, password, host
//!   and port; for `file:` the same path; for any other non-HTTP(S) scheme
//!   only the fragment may differ). The kernel cannot compare URL components
//!   (the URL functions are parameters) and checks the origin, which is
//!   what the address bar's integrity needs. Two deviations follow: a
//!   renderer may change a URL's username or password, which HTML forbids
//!   (the renderer refuses it; a compromised renderer gains nothing an origin
//!   could not already show); and a document with an opaque origin (`file:`,
//!   `data:`, `about:blank`) cannot update the address bar at all, though HTML
//!   lets it change the fragment (listed).
//! - **`replace` is not read.** The kernel keeps no session history, so
//!   `pushState` and `replaceState` do the same thing to it.
//!
//! # Popups (phase-7.md item 7.16)
//!
//! - **`OpenTab { url }`** is `window.open` and `target=_blank`
//!   ([`open_tab_from`]). A committed renderer asks the kernel to open a new
//!   tab at `url`, resolved against its committed URL as `Navigate`'s is. The
//!   kernel does it only if it holds **transient user activation** for the
//!   sender, which it recorded itself from a real [`Event::Input`] the host
//!   delivered to the sender's tab (a click or a key; not a scroll): the
//!   renderer's word is never read, and no field of the message says so. The
//!   tab is the host's own `OpenTab` without a script
//!   ([`open_tab`]): a new renderer locked to the URL's origin that starts the
//!   fetch. An `OpenTab` before the renderer's first commit is a disallowed
//!   frame (killed), as `UpdateUrl` is. There is no reply: a refused popup
//!   changes nothing and the renderer is not told (a deviation: `window.open`
//!   would return `null`; the renderer cannot tell a refusal from a tab that
//!   failed to load).
//! - **Activation is a lock-tagged table** ([`Activation`], [`State::acts`]),
//!   as 5.18's titles and 7.16's document URLs are: an entry carries the
//!   renderer's id and lock and is read only by that pair
//!   ([`activation_left`]). An activating input to a committed renderer
//!   (re)sets its entry to [`activation_window`] (HTML §6.4.3 "activation
//!   notification"); a popup that passes consumes it (HTML "consume user
//!   activation"); a same-origin commit forgets it (the new document has
//!   none); a renderer replaced, killed or exited leaves its entry, never
//!   read again because ids are not reused (the table grows by at most one
//!   entry per renderer that was ever given an input, as the GPU records
//!   do).
//! - **Time is a count of the kernel's own steps, not wall time.** The
//!   window is [`activation_window`] (1000) **clock ticks**: every `Tick`
//!   event lowers every entry by one ([`age_activations`], saturating at 0),
//!   and an entry with 0 left is expired. A tick is the only step that
//!   measures time, and the host sends one before every other event it gives
//!   the kernel and whenever it is idle (`clazel::Browser::event` and its
//!   pump), so a window of N ticks is at most N host events or idle polls
//!   after the input. What the kernel can check, it checks: the theorem
//!   [`crate::statements::popup_needs_input_statement`] counts `Tick` events
//!   between the `Input` and the popup. How long that is on the wall depends
//!   on the host's tick rate, not on the page (a page cannot send the kernel
//!   a `Tick`); that is the deviation from HTML's wall-time "transient
//!   activation duration" (listed). Only ticks are counted, not the
//!   renderer's own frames, so a page that sends many frames does not shorten
//!   its window, and one other domain's events never change it (a `Tick` is
//!   public: `crate::domain::obs` holds the time).
//! - **Which inputs activate**: kind 0 (a click) and kind 2 (a key), as
//!   HTML's activation-triggering input events (`mousedown`, `pointerup`,
//!   `keydown`) are; not kind 1 (a scroll). The schema fixes no key code, so
//!   HTML's exclusion of the Escape key is not made (listed).
//! - **A popup's URL** that decodes and resolves but has no lock (an invalid
//!   origin, a `javascript:` URL: below) opens no tab and still consumes the
//!   activation, as a blocked `window.open` does in browsers that consume
//!   before navigating; one that does not decode or resolve changes nothing.
//! - **Noninterference.** A popup from a renderer of another domain is
//!   replaced in a purge by the host's `OpenTab` without a script at the
//!   resolved URL ([`crate::domain::declassified`]): what crosses domains is
//!   that a tab opened at that URL, as for a `Navigate`. Its decision to open
//!   (the activation) stays in its own domain.
//!
//! # `javascript:` URLs (phase-7.md item 7.16)
//!
//! - **The kernel refuses scheme `javascript`** in [`lock_of_url`], which
//!   every URL a renderer is locked to passes through: a URL the user types
//!   (`OpenTab`, `NavigateTab`, from the host), a renderer's `Navigate`,
//!   `Submit`, `OpenTab` and `UpdateUrl`, and the final URL of a fetch (a
//!   redirect to a `javascript:` URL ends the navigation as one with no
//!   lock does). The renderer runs the `javascript:` URLs of links the page
//!   drew itself (HTML §7.4.2.2 of "navigate", step 12's script-URL case,
//!   which the document's own scripts handle); the kernel never commits one.
//!   Whether a string is one is a parameter ([`UrlFns::is_javascript`]), as
//!   its origin is; the shipped instantiation reads the scheme the basic
//!   URL parser gives ([`crate::urls`]). `theorem_no_javascript_url`: no
//!   renderer, committed or not, ever holds a `javascript:` URL. A
//!   renderer's `Navigate` or `Submit` to one is answered with
//!   [`error_fetch`] (the kernel does not fetch it, as before the lock
//!   refused it: [`error_unlocked`]), not [`error_bad_url`].
//!
//! # A page that stopped responding (phase-7.md 7.0(g))
//!
//! - **The host observes, the kernel decides.** The host reports
//!   [`Event::RendererUnresponsive`] for a renderer that has left what the
//!   host wrote to it unanswered for the host's time (10 seconds); how the
//!   host tells is the host's (`crates/clazel/src/lib.rs`, `Host::notices`).
//!   The kernel answers with [`Output::NotResponding`] for the renderer's
//!   tab, the "this page stopped responding" notice with its end and wait
//!   choices, only if the tab is visible ([`renderer_unresponsive`]).
//!   Otherwise it does nothing. The step changes no state
//!   (`theorem_not_responding`).
//! - **Visible is "the host has sized it".** The kernel has no notion of a
//!   tab in front: the host gives a tab a content area with
//!   [`Event::Resize`] ([`tab_visible`]: the tab has a viewport). A tab
//!   opened without one (a user script, a headless test, a tab the host
//!   never laid out) is in the background, and its stuck renderer gets no
//!   notice. A host with several tabs per window, or a minimised window,
//!   would need an event for which tab is shown; not modelled (listed in
//!   the README).
//! - **The notice holds no kernel state.** What the user answers is the
//!   host's: "end" is the host killing the renderer and reporting
//!   [`Event::RendererExited`], as for any exit; "wait" restarts the host's
//!   timer, so a page still stuck is reported again; a renderer that answers
//!   again, or ends, takes the notice down in the host. None of these
//!   changes what the kernel decides, so the kernel keeps no record of the
//!   notice, and the noninterference relation gains no field.
//! - **Noninterference.** A `RendererUnresponsive` belongs to its renderer's
//!   domain ([`crate::domain::event_domain`]), as its frames do: a page
//!   chooses whether it is stuck. It has no declassified part, and its one
//!   output is addressed by the renderer's tab, so it reaches no other
//!   domain.
//!
//! # The GPU crash policy (phase-5.md item 5.17c)
//!
//! The item's four rules over the host's new event `GpuExited` and 5.18's
//! `GpuReady` and `GpuRefused`, with the numbers stated once:
//! [`gpu_window`] (five minutes), [`gpu_exits`] and [`gpu_sites`] (three).
//! This is the specification of the policy; `clazel-gpu`'s `policy.rs`, built
//! first (item 5.17c, on its own branch), is to be removed where the two
//! branches join (the crate README says why).
//!
//! - **`GpuExited { id }`, not `{ tab }`.** The host attaches the id of the
//!   renderer whose GPU process exited, as it does for `FromGpu`. The item
//!   names `{ tab }`; by id, an exit of a GPU process that was replaced (a
//!   cross-origin navigation) names no live renderer and is ignored, which a
//!   tab could not tell.
//! - **One record per renderer** ([`GpuRec`]), tagged with its id and lock as
//!   5.18's titles are, and read only by that pair ([`gpu_rec_of`]). A
//!   renderer with none has a process just started ([`gpu_of`]). Records are
//!   not removed when their renderer goes (ids are never reused, so a stale
//!   one is never read); the table grows by one small record per renderer
//!   that ever had a GPU process message or exit, listed in the README.
//! - **Per renderer, so per origin, not per site.** Rule 2 says a tab goes to
//!   software "until it navigates to another site"; here until its renderer
//!   is replaced, which a navigation to another origin of the same site also
//!   does. A tab may so go back to hardware sooner, and count afresh.
//! - **Time is the kernel's** ([`State::now`], seconds, from the host's
//!   `Tick`, which comes before every event): an exit is counted at `now`. A
//!   time before a recorded one counts as no time passed.
//! - **Which mode a process starts in.** A new tab's or a new renderer's GPU
//!   process is `Spawn { id, Gpu }`, as in item 5.18: the run's mode. The
//!   kernel tells the host once, with [`Output::GpuAllSoftware`], when every
//!   tab goes to software; from then on the host starts every `Policy::Gpu`
//!   process in software. A restart names its mode: [`Policy::GpuSoftware`],
//!   or `Policy::Gpu` only while not every tab is in software.
//! - **Rule 1, the restart** ([`gpu_restart_outputs`]): a new GPU process for
//!   the renderer, and the tab's viewport again to the renderer and the new
//!   process, which makes the renderer send its whole list again. The
//!   renderer cannot receive a new descriptor (no `recvmsg` in its sandbox),
//!   so the host keeps the GPU process's end of the list channel it made at
//!   the first spawn and gives it to the new process. The tab keeps its last
//!   `Paint`, which is the host's.
//! - **Rules 2 and 4 count the record's last exits in its current mode**
//!   ([`GpuRec::exits`], newest first, at most two): the third within the
//!   window ([`third_exit`]) moves a hardware process to software, or stops a
//!   software one ([`Output::GpuStopped`]). A change of mode clears them.
//! - **Rule 3 counts hardware exits while drawing, by site** (the renderer's
//!   [`crate::domain::Domain`]), keeping the most recent distinct sites
//!   ([`GpuState::sites`], at most two): an exit with two other sites within
//!   the window ([`site_demotes`]) puts every tab in software.
//! - **A refusal is the machine's.** An exit before `GpuReady` in hardware
//!   puts every tab in software and restarts the tab in software; it is not
//!   counted by site, since no page has reached a process before `GpuReady`
//!   (it reads no list until then). `GpuRefused` itself changes nothing: the
//!   refused process exits next, and that exit is the refusal. An exit before
//!   `GpuReady` in software is rule 4 (software cannot start).
//! - **No fallback (macOS) is the host's.** The kernel always has software to
//!   ask for; a host with none starts no process for `Policy::GpuSoftware`, or
//!   for `Policy::Gpu` after `GpuAllSoftware`, and draws the notice itself.
//!   `--gpu=software` is the host's [`Event::GpuSoftware`] at start.
//! - **`GpuReady { software: true }` from a process started in hardware**
//!   (the loader offered only a software driver) marks the record software,
//!   so its exits count as software ones; `software: false` from one started
//!   in software changes nothing.
//! - **A frame is painted only from a running process** (5.18's paint
//!   theorems over restarts): a `FrameReady` while the record is not running
//!   (after an exit, until the new process's `GpuReady`) is dropped, so a late
//!   frame of an exited process is never shown.
//! - **Every-tab software takes effect at each tab's next start.** No running
//!   process is ended for it, so an exit changes no other tab's state or
//!   output (`theorem_gpu_exit_contained`).
//! - **A reload does not try again.** Rule 4's "reloading tries once more" is
//!   not built: a stopped tab starts again when its renderer is replaced
//!   (another origin) or the tab is opened again. Restarting on a same-origin
//!   commit adds outputs to the commit path every navigation theorem covers,
//!   and is left for a later change (listed in the README).
//! - **Noninterference.** A `GpuExited` belongs to its renderer's domain, as
//!   its frames do. Its declassified part is exactly what it does to what
//!   every tab shares: an exit before `GpuReady` in hardware is
//!   [`Event::GpuSoftware`] (every tab to software), a hardware exit while
//!   drawing is [`Event::GpuSiteExit`] (its site counted, and every tab to
//!   software if that makes three); nothing else of another domain's exit
//!   reaches an observer. That is the one channel the item specifies, and it
//!   carries, per exit, the site's lock to the shared count and one bit out of
//!   it.

#[allow(unused_imports)]
use vstd::prelude::*;

verus! {


// ---------------------------------------------------------------------
// The URL functions.
// ---------------------------------------------------------------------

/// The type of [`UrlFns::resolve`].
pub type Resolver = spec_fn(Seq<u32>, Seq<u32>) -> Option<Seq<u32>>;

/// What the kernel needs to know of URL strings (code points). See the first
/// modelling choice. Item 2.13 instantiates these with `url_origin` over the
/// basic URL parser; every theorem holds for all of them.
pub struct UrlFns {
    /// URL §4.7 "origin" of an absolute URL string; `None` if the string
    /// does not parse. An opaque origin it returns is replaced by the
    /// kernel ([`lock_of_origin`]).
    pub origin_of: spec_fn(Seq<u32>) -> Option<clazel_origin::spec::Origin>,
    /// The path of an absolute URL string, serialized (URL §4.5): the
    /// `clazel_cookie::storage::spec::RequestUrl.path` of cookie matching.
    pub path_of: spec_fn(Seq<u32>) -> Seq<u8>,
    /// The basic URL parser with a base: `resolve(base, input)` is the
    /// serialization of the result of parsing `input` against the absolute
    /// URL `base`, or `None` for failure.
    pub resolve: Resolver,
    /// Whether the absolute URL string parses to a URL whose scheme is
    /// `javascript` (item 7.16). The kernel never locks a renderer to one
    /// ([`lock_of_url`]).
    pub is_javascript: spec_fn(Seq<u32>) -> bool,
}

// ---------------------------------------------------------------------
// The fetch (item 3.7).
// ---------------------------------------------------------------------

/// The state of item 3.6's transducer for one navigation.
pub type FetchState = clazel_fetch::transducer::spec::State;

/// What the network shell reports of a connection: the transducer's `Input`
/// (`Connected`, `Bytes`, `Closed` or `Error`).
pub type NetInput = clazel_fetch::transducer::spec::Input;

/// What the transducer asks for (`Connect`, `Send`, `Close`, `Done`, `Fail`).
pub type NetAction = clazel_fetch::transducer::spec::Action;

/// One `Set-Cookie` line a response carried, with the request it answers:
/// RFC 6265bis §5.7's inputs ("receives a cookie"). The transducer's `Stored`
/// jar operation, as [`store_one`] reads it.
pub struct HttpStore {
    /// The `Set-Cookie` field value.
    pub line: Seq<u8>,
    /// The URL of the request the response answers.
    pub url: clazel_cookie::storage::spec::RequestUrl,
    /// The request context ("HTTP", with the redirect chain's same-site
    /// status).
    pub ctx: clazel_cookie::storage::spec::RequestContext,
}

/// The transducer, as a parameter of the kernel (see the modelling choices).
/// Item 3.6's `step` and `start` are `clazel_fetch::transducer::spec`'s,
/// over these; the theorems hold for every value.
pub struct FetchFns {
    /// The response parser the transducer reads the connection's octets with.
    pub http: clazel_fetch::transducer::spec::HttpFns,
    /// The URL-side functions of the transducer: the redirect `Location`
    /// parser, the URL origin, the cookie request URL and the Public Suffix
    /// List it reads the jar with. (The shipped kernel gives the same list
    /// as the kernel's `rules`.)
    pub urls: clazel_fetch::transducer::spec::UrlFns,
    /// The URL parser on a navigation URL (a string of code points the
    /// kernel has accepted): the URL record the transducer fetches, or
    /// `None` for failure.
    pub parse: spec_fn(Seq<u32>) -> Option<clazel_url::url::spec::Url>,
}

// ---------------------------------------------------------------------
// State, events and outputs.
// ---------------------------------------------------------------------

/// One key and value pair of a Storage object's map (HTML §12.2.1), as
/// UTF-8 octets.
pub struct StorageEntry {
    /// The key.
    pub key: Seq<u8>,
    /// The value.
    pub value: Seq<u8>,
}

/// A renderer process, from the kernel's side.
pub struct Renderer {
    /// Whether a document has been committed in it: false only from an
    /// `OpenTab` without a script until the first commit of its tab's fetch.
    pub committed: bool,
    /// The renderer's id (never sent to any renderer).
    pub id: nat,
    /// The tab it renders (the id of the first renderer of the tab).
    pub tab: nat,
    /// The URL it committed, absolute (before its first commit, the URL its
    /// tab was opened at).
    pub url: Seq<u32>,
    /// Its lock: the origin of `url`, chosen by the kernel
    /// ([`lock_of_url`]). The one origin this renderer ever serves.
    pub lock: clazel_origin::spec::Origin,
    /// The navigation its tab has in flight (item 3.7); `None` once it
    /// commits or fails.
    pub pending: Option<Navigation>,
}

/// The size of a tab's content area (item 5.18), as the host gives it.
pub struct Viewport {
    /// Its width, in device pixels.
    pub width: u64,
    /// Its height, in device pixels.
    pub height: u64,
    /// Device pixels per CSS pixel (1 or 2).
    pub scale: u64,
}

/// A tab's viewport (item 5.18).
pub struct TabViewport {
    /// The tab.
    pub tab: nat,
    /// Its viewport.
    pub viewport: Viewport,
}

/// A renderer's title (item 5.18): the last `Title` renderer `id`, locked to
/// `lock`, sent. See the modelling choices.
pub struct Titled {
    /// The renderer's id.
    pub id: nat,
    /// The renderer's lock.
    pub lock: clazel_origin::spec::Origin,
    /// The title, as UTF-8 octets.
    pub title: Seq<u8>,
}

/// A document's URL after a `pushState` or `replaceState` (item 7.16): the
/// URL renderer `id`, locked to `lock`, last set with an accepted
/// `UpdateUrl`, since its last commit. See the modelling choices.
pub struct DocUrl {
    /// The renderer's id.
    pub id: nat,
    /// The renderer's lock.
    pub lock: clazel_origin::spec::Origin,
    /// The document's URL, absolute.
    pub url: Seq<u32>,
}

/// A renderer's transient user activation (item 7.16): the clock ticks it has
/// left, since the kernel last delivered it an activating input. See the
/// modelling choices.
pub struct Activation {
    /// The renderer's id.
    pub id: nat,
    /// The renderer's lock.
    pub lock: clazel_origin::spec::Origin,
    /// The ticks left; 0 is expired.
    pub left: nat,
}

/// One event of the user's on a tab's content area (item 5.18): the fields
/// of the `Input` message (`clazel_ipc::message::spec`).
pub struct UserInput {
    /// 0 a click, 1 a scroll, 2 a key.
    pub kind: u64,
    /// The position's x, in device pixels.
    pub x: u64,
    /// The position's y, in device pixels.
    pub y: u64,
    /// Whether the scroll delta is negative.
    pub negative: bool,
    /// The scroll delta's magnitude, in device pixels.
    pub delta: u64,
    /// The key's code.
    pub key: u64,
}

/// A style sheet or script fetch in flight (items 5.19 and 7.16).
pub struct SubFetch {
    /// The renderer that asked.
    pub renderer: nat,
    /// Its lock.
    pub lock: clazel_origin::spec::Origin,
    /// The renderer's serial number for it.
    pub serial: nat,
    /// The renderer's own id for it, which every answer carries.
    pub request: u64,
    /// Whether it is a script fetch (`FetchScript`, item 7.16), answered
    /// with `Script*` frames, and not a style sheet fetch (`FetchStyle`),
    /// answered with `Style*` frames.
    pub script: bool,
    /// The renderer's tab, which owns its connections.
    pub tab: nat,
    /// The transducer's state.
    pub fetch: FetchState,
    /// The connection the transducer last asked for (1 the first; 0 none).
    pub hop: nat,
    /// When it started.
    pub started: int,
    /// The partition key of its connections: the renderer's domain.
    pub partition: crate::domain::Domain,
    /// Whether the renderer's document has since been replaced by a commit.
    pub ended: bool,
    /// For a `fetch()` or XHR request (`Fetch`, item 7.16), its mode (0
    /// "same-origin", 1 "cors", 2 "no-cors"), answered with `Fetch*` frames
    /// ([`api_end`]); `None` for a style sheet or script fetch.
    pub api: Option<u64>,
}

/// A renderer's count of sub-fetches (item 5.19).
pub struct SubCount {
    /// The renderer.
    pub renderer: nat,
    /// Its lock.
    pub lock: clazel_origin::spec::Origin,
    /// Sub-fetches it has started (the next serial number).
    pub serial: nat,
    /// Sub-fetches it has started since its last commit.
    pub in_document: nat,
}

/// A navigation in flight: the fetch of the URL the tab is navigating to.
pub struct Navigation {
    /// The URL the tab is navigating to (absolute; what `begin_navigation`
    /// locked). The fetch may redirect elsewhere.
    pub url: Seq<u32>,
    /// The state of the fetch: item 3.6's transducer, which only the `Net`
    /// events of this navigation's connections step.
    pub fetch: FetchState,
    /// The domain of the renderer that started the navigation: the
    /// partition key of every connection the fetch opens.
    pub partition: crate::domain::Domain,
}

/// Where a connection goes: the network half of an origin, as the transducer
/// asks for it.
pub struct Endpoint {
    /// The host, as the resolver takes it.
    pub host: Seq<u8>,
    /// The port.
    pub port: nat,
    /// Whether to speak TLS on it.
    pub tls: bool,
}

/// A connection the kernel has asked the network shell for and not closed.
pub struct Connection {
    /// Its id: from [`State::next_conn`], never reused.
    pub id: nat,
    /// The tab whose navigation opened it, and the only tab its events and
    /// outputs concern.
    pub tab: nat,
    /// The origin it connects to.
    pub endpoint: Endpoint,
    /// The partition key: the domain the navigation belongs to. A connection
    /// is chosen for a fetch only within its own partition
    /// ([`choose_connection`]).
    pub partition: crate::domain::Domain,
}

/// The kernel's state.
pub struct State {
    /// The live renderers.
    pub renderers: Seq<Renderer>,
    /// The cookie jar (`clazel-cookie`, item 2.9).
    pub jar: Seq<clazel_cookie::storage::spec::Cookie>,
    /// Web Storage (HTML §12.2.1): an origin's ordered list of key and
    /// value pairs. Only tuple origins with a non-empty list are in the
    /// map ([`set_storage`]).
    pub storage: Map<clazel_origin::spec::Origin, Seq<StorageEntry>>,
    /// The next fresh renderer (and tab) id.
    pub next_id: nat,
    /// The open connections, each owned by one tab with a navigation in
    /// flight (item 3.7).
    pub conns: Seq<Connection>,
    /// The next fresh connection id.
    pub next_conn: nat,
    /// The current time, seconds since 1601-01-01T00:00:00Z (the unit of
    /// `clazel-cookie`).
    pub now: int,
    /// The tabs' viewports (item 5.18), at most one per tab.
    pub viewports: Seq<TabViewport>,
    /// The renderers' titles (item 5.18), at most one per renderer.
    pub titles: Seq<Titled>,
    /// The style sheet fetches in flight (item 5.19).
    pub subfetches: Seq<SubFetch>,
    /// The renderers' counts of style sheet fetches (item 5.19).
    pub subcounts: Seq<SubCount>,
    /// The GPU crash policy's state (item 5.17c).
    pub gpu: GpuState,
    /// The documents' URLs set by `pushState` and `replaceState` (item
    /// 7.16), at most one per renderer.
    pub doc_urls: Seq<DocUrl>,
    /// The renderers' transient user activations (item 7.16), at most one
    /// per renderer.
    pub acts: Seq<Activation>,
}

/// What can happen to the kernel.
pub enum Event {
    /// A whole frame arrived on the socket of renderer `id` (the host shell
    /// attaches `id` from the socket, never from the frame).
    FromRenderer {
        /// The renderer whose socket it was.
        id: nat,
        /// The raw frame bytes.
        bytes: Seq<u8>,
    },
    /// The user typed an absolute URL into a new tab: the page is fetched,
    /// or, with a script (the Phase 2 path), committed at once with it.
    OpenTab {
        /// The URL.
        url: Seq<u32>,
        /// A user script the document runs instead of a fetch.
        script: Option<Seq<u8>>,
    },
    /// The user typed an absolute URL into an existing tab.
    NavigateTab {
        /// The tab.
        tab: nat,
        /// The URL.
        url: Seq<u32>,
    },
    /// Item 6.16: the declassified part of a renderer's `Submit` (see
    /// [`crate::domain::declassified`]): the tab's renderer starts navigating
    /// to the URL with the request `req`. It is what a `Submit` of another
    /// domain's renderer is replaced by in a purge, so that two related runs
    /// start the same navigation with the same request. The host shell never
    /// produces it (it has no `EventRecord`); a theorem about what a real run
    /// does leaves it out of the trace (`crate::statements::no_submit_tab`).
    SubmitTab {
        /// The tab.
        tab: nat,
        /// The URL.
        url: Seq<u32>,
        /// The request.
        req: clazel_fetch::request::spec::Req,
    },
    /// The network shell reports on a connection the kernel asked for
    /// (item 3.7): it is open, bytes arrived, the peer closed it, or it
    /// failed.
    Net {
        /// The connection.
        conn: nat,
        /// What happened to it.
        input: NetInput,
    },
    /// The process of renderer `id` exited (or the host killed it).
    RendererExited {
        /// The renderer.
        id: nat,
    },
    /// The clock advanced to `time`.
    Tick {
        /// The time, seconds since 1601-01-01T00:00:00Z.
        time: int,
    },
    /// A whole frame arrived on the socket of the GPU process paired with
    /// renderer `id` (item 5.18; the host attaches `id` from the socket,
    /// never from the frame).
    FromGpu {
        /// The renderer whose GPU process's socket it was.
        id: nat,
        /// The raw frame bytes.
        bytes: Seq<u8>,
    },
    /// The host sized the content area of `tab` (item 5.18).
    Resize {
        /// The tab.
        tab: nat,
        /// The width, in device pixels.
        width: u64,
        /// The height, in device pixels.
        height: u64,
        /// Device pixels per CSS pixel (1 or 2).
        scale: u64,
    },
    /// The network shell reports on connection `hop` of sub-fetch `serial`
    /// of renderer `renderer` (item 5.19).
    SubNet {
        /// The renderer.
        renderer: nat,
        /// The sub-fetch's serial number.
        serial: nat,
        /// The connection.
        hop: nat,
        /// What happened to it.
        input: NetInput,
    },
    /// The user clicked, scrolled or typed on the content area of `tab`
    /// (item 5.18).
    Input {
        /// The tab.
        tab: nat,
        /// What the user did.
        input: UserInput,
    },
    /// The GPU process paired with renderer `id` exited (item 5.17c; the host
    /// attaches `id` from the process it started, as for `FromGpu`).
    GpuExited {
        /// The renderer whose GPU process it was.
        id: nat,
    },
    /// Every tab is in software from its next start, for the rest of the run
    /// (item 5.17c): the host's `--gpu=software`, sent once at start. It is
    /// also the declassified part of another domain's GPU process refusing
    /// the machine's GPU (`crate::domain::declassified`).
    GpuSoftware,
    /// A hardware GPU process of a renderer locked to `lock` exited while
    /// drawing (item 5.17c): the shared count of sites. The host never sends
    /// it; it is the declassified part of another domain's `GpuExited`
    /// (`crate::domain::declassified`), so that the noninterference theorem
    /// states exactly what crosses domains: rule 3's count.
    GpuSiteExit {
        /// The lock of the renderer whose GPU process it was.
        lock: clazel_origin::spec::Origin,
    },
    /// Renderer `id` has left what the host wrote to it unanswered for the
    /// host's time (phase-7.md 7.0(g); the host attaches `id` from the
    /// channel, as for `FromRenderer`).
    RendererUnresponsive {
        /// The renderer.
        id: nat,
    },
}

/// The sandbox policy a process is spawned under.
pub enum Policy {
    /// The renderer sandbox: no file, socket or process access (item 2.14).
    Renderer,
    /// The GPU process paired with the renderer of the same id, in its own
    /// sandbox (items 5.17b, 5.21a): no window-system connection and no
    /// network (item 5.18). It runs on the hardware device, or in software
    /// once the host has been told [`Output::GpuAllSoftware`] (item 5.17c).
    Gpu,
    /// The GPU process paired with the renderer of the same id, started in
    /// software (item 5.17c): lavapipe or WARP, in 5.21a's sandbox without
    /// device access.
    GpuSoftware,
}

/// What the kernel does.
pub enum Output {
    /// Send a whole frame to renderer `id`.
    ToRenderer {
        /// The renderer.
        id: nat,
        /// The frame.
        bytes: Seq<u8>,
    },
    /// Start a renderer process with this id and policy.
    Spawn {
        /// The new renderer.
        id: nat,
        /// Its sandbox.
        policy: Policy,
    },
    /// Kill the renderer process with this id, and the GPU process paired
    /// with it (item 5.18).
    Kill {
        /// The renderer.
        id: nat,
    },
    /// Ask the network shell to open connection `conn` (item 3.7). Addressed
    /// to no renderer; the shell reports `Connected` or `Error` as
    /// `Net { conn, .. }`.
    Connect {
        /// The connection.
        conn: nat,
        /// The host, as the resolver takes it.
        host: Seq<u8>,
        /// The port.
        port: nat,
        /// Whether to speak TLS on it.
        tls: bool,
    },
    /// Write these octets to connection `conn`: bytes the kernel built.
    Send {
        /// The connection.
        conn: nat,
        /// The octets.
        bytes: Seq<u8>,
    },
    /// Close connection `conn` (a no-op for the shell if it is already
    /// closed).
    Close {
        /// The connection.
        conn: nat,
    },
    /// Show the user what the renderer of `tab` displays (phase-4.md item
    /// 4.12), under the address line `url`. Addressed to the user, not to a
    /// renderer; `tab` and `url` come from the kernel's state.
    Show {
        /// The tab.
        tab: nat,
        /// Its renderer's committed URL.
        url: Seq<u32>,
        /// The title the renderer displays.
        title: Seq<u8>,
        /// The text it displays.
        text: Seq<u8>,
        /// The links it displays.
        links: Seq<Seq<u8>>,
    },
    /// Ask the network shell to open connection `hop` of sub-fetch `serial`
    /// of renderer `renderer` (item 5.19).
    SubConnect {
        /// The renderer.
        renderer: nat,
        /// The sub-fetch.
        serial: nat,
        /// The connection.
        hop: nat,
        /// The host.
        host: Seq<u8>,
        /// The port.
        port: nat,
        /// Whether to speak TLS on it.
        tls: bool,
    },
    /// Write these octets to that sub-fetch connection (item 5.19).
    SubSend {
        /// The renderer.
        renderer: nat,
        /// The sub-fetch.
        serial: nat,
        /// The connection.
        hop: nat,
        /// The octets.
        bytes: Seq<u8>,
    },
    /// Close that sub-fetch connection (item 5.19; harmless if closed).
    SubClose {
        /// The renderer.
        renderer: nat,
        /// The sub-fetch.
        serial: nat,
        /// The connection.
        hop: nat,
    },
    /// Send a whole frame to the GPU process paired with renderer `id`
    /// (item 5.18).
    ToGpu {
        /// The renderer whose GPU process it is.
        id: nat,
        /// The frame.
        bytes: Seq<u8>,
    },
    /// Show the user buffer `buffer` of the GPU process of `tab`'s renderer
    /// in the tab's content area, with `url` in the address bar and `title`
    /// as the tab's title (item 5.18). Addressed to the user, not to a
    /// process; `tab`, `url` and `title` come from the kernel's state. The
    /// host changes the address bar and the surface together.
    Paint {
        /// The tab.
        tab: nat,
        /// Its renderer's committed URL.
        url: Seq<u32>,
        /// Its renderer's title.
        title: Seq<u8>,
        /// The buffer's id in the GPU process's ring.
        buffer: u64,
        /// The frame's width, in device pixels.
        width: u64,
        /// The frame's height, in device pixels.
        height: u64,
    },
    /// The GPU process of `tab`'s renderer is not restarted (item 5.17c, rule
    /// 4): the host draws the notice in the tab's content area, with `url`
    /// and the reason, until the tab navigates to another origin. Addressed
    /// to the user, like `Paint`; `tab` and `url` come from the kernel's
    /// state.
    GpuStopped {
        /// The tab.
        tab: nat,
        /// Its renderer's URL.
        url: Seq<u32>,
    },
    /// Every tab is in software from its next start (item 5.17c, rules 3 and
    /// the refusal): the host starts every later [`Policy::Gpu`] process in
    /// software. Addressed to the host, not to a renderer or tab; given once,
    /// when the kernel's bit is set.
    GpuAllSoftware,
    /// The page of `tab` stopped responding (phase-7.md 7.0(g)): the host
    /// shows the notice in the tab, with the choices to end the page or wait,
    /// and asks the user. Addressed to the user, like `Paint`; `tab` comes
    /// from the kernel's state.
    NotResponding {
        /// The tab.
        tab: nat,
    },
}

/// A document to commit (phase-4.md item 4.12): its content type, its kind
/// and its body.
pub struct Document {
    /// The response's combined `Content-Type` field value, or empty.
    pub content_type: Seq<u8>,
    /// [`kind_document`] or [`kind_script`].
    pub kind: u64,
    /// The body.
    pub body: Seq<u8>,
}

/// The kernel before anything happens.
pub open spec fn init_state() -> State {
    State { renderers: seq![], jar: seq![], storage: Map::empty(), next_id: 0, conns: seq![], next_conn: 0, now: 0, viewports: seq![], titles: seq![], subfetches: seq![], subcounts: seq![], gpu: init_gpu(), doc_urls: seq![], acts: seq![] }
}

// ---------------------------------------------------------------------
// Error codes and frames.
// ---------------------------------------------------------------------

/// `Error` code: a "SecurityError" (`localStorage` of an opaque origin).
pub open spec fn error_security() -> u64 {
    1
}

/// `Error` code: a "QuotaExceededError".
pub open spec fn error_quota() -> u64 {
    2
}

/// `Error` code: the `Navigate` URL could not be decoded, resolved or locked.
pub open spec fn error_bad_url() -> u64 {
    3
}

/// `Error` code: the reply could not be encoded as one frame.
pub open spec fn error_encode() -> u64 {
    4
}

/// `Error` code: the fetch of a navigation failed (item 3.7).
pub open spec fn error_fetch() -> u64 {
    5
}

/// The code a `Navigate` or `Submit` to the resolved URL `url` is answered
/// with when the kernel can give it no lock (item 7.16): a `javascript:` URL
/// is one the kernel never fetches, as before it was refused by the lock
/// ([`error_fetch`], which a navigation the transducer does not take also
/// gets), and every other URL without a lock is a bad URL ([`error_bad_url`]).
pub open spec fn error_unlocked(urls: UrlFns, url: Seq<u32>) -> u64 {
    if (urls.is_javascript)(url) {
        error_fetch()
    } else {
        error_bad_url()
    }
}

/// The frame holding `m`, if it can be sent: its tokens are one data item of
/// the CBOR profile and the payload is within `MAX_FRAME`.
pub open spec fn frame_of(m: clazel_ipc::message::spec::Message) -> Option<Seq<u8>> {
    if clazel_ipc::message::spec::message_ok(m) && clazel_ipc::frame::spec::payload_ok(clazel_ipc::message::spec::encode_message(m)) {
        Some(clazel_ipc::frame::spec::encode_frame(clazel_ipc::message::spec::encode_message(m)))
    } else {
        None
    }
}

/// The frame of `Error { code }`.
pub open spec fn error_frame(code: u64) -> Seq<u8> {
    clazel_ipc::frame::spec::encode_frame(clazel_ipc::message::spec::encode_message(clazel_ipc::message::spec::Message::Error { code }))
}

/// The bytes sent for `m`: its frame, or [`error_encode`]'s if it has none.
pub open spec fn reply_frame(m: clazel_ipc::message::spec::Message) -> Seq<u8> {
    match frame_of(m) {
        Some(f) => f,
        None => error_frame(error_encode()),
    }
}

/// `Commit`'s kind for a document the renderer parses.
pub open spec fn kind_document() -> u64 {
    0
}

/// `Commit`'s kind for a user script (the Phase 2 script path).
pub open spec fn kind_script() -> u64 {
    1
}

/// The `Body` frames of `body`, in order: consecutive pieces of at most
/// `max_body_chunk` octets, none for an empty body.
pub open spec fn body_frames(body: Seq<u8>) -> Seq<u8>
    decreases body.len(),
{
    if body.len() == 0 {
        seq![]
    } else if body.len() <= clazel_ipc::message::spec::max_body_chunk() {
        reply_frame(clazel_ipc::message::spec::Message::Body { bytes: body })
    } else {
        reply_frame(clazel_ipc::message::spec::Message::Body { bytes: body.take(clazel_ipc::message::spec::max_body_chunk() as int) })
            + body_frames(body.skip(clazel_ipc::message::spec::max_body_chunk() as int))
    }
}

/// The frames that commit `doc` at `url`: `Commit`, the `Body` frames and
/// `BodyEnd`, as the octets of one write. The URL is sent as UTF-8 (the
/// Encoding Standard's encoder).
pub open spec fn commit_frames(url: Seq<u32>, doc: Document) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::Commit { url: clazel_encoding::utf8::spec::utf8_encode(url), content_type: doc.content_type, kind: doc.kind })
        + body_frames(doc.body) + reply_frame(clazel_ipc::message::spec::Message::BodyEnd)
}

/// The field name `content-type`.
pub open spec fn content_type_name() -> Seq<u8> {
    seq![0x63u8, 0x6F, 0x6E, 0x74, 0x65, 0x6E, 0x74, 0x2D, 0x74, 0x79, 0x70, 0x65]
}

/// The document a fetch's response commits: kind 0, the combined value of
/// its `Content-Type` field lines (RFC 9110 §5.2 and §5.3, through
/// `clazel-http`'s `combined_field_value`), or empty if it has none, and its
/// body.
pub open spec fn response_document(response: clazel_http::message::spec::Response) -> Document {
    Document {
        content_type: match clazel_http::field::spec::combined_field_value(response.fields, content_type_name()) {
            Some(v) => v,
            None => seq![],
        },
        kind: kind_document(),
        body: response.body,
    }
}

/// The document of a user script: kind 1, no content type.
pub open spec fn script_document(script: Seq<u8>) -> Document {
    Document { content_type: seq![], kind: kind_script(), body: script }
}

/// A single `ToRenderer` of `m` to renderer `r`.
pub open spec fn reply(r: Renderer, m: clazel_ipc::message::spec::Message) -> Seq<Output> {
    seq![Output::ToRenderer { id: r.id, bytes: reply_frame(m) }]
}

// ---------------------------------------------------------------------
// Locks.
// ---------------------------------------------------------------------

/// A tuple origin that can hold cookies and storage: a null domain, and a
/// host that canonicalizes to a non-empty name.
pub open spec fn valid_tuple_origin(o: clazel_origin::spec::Origin) -> bool {
    match o {
        clazel_origin::spec::Origin::Opaque(_) => false,
        clazel_origin::spec::Origin::Tuple { host, domain, .. } => domain is None && match clazel_cookie::matching::spec::canonicalize_a_host_name(
            Some(host),
        ) {
            Some(h) => h.name.len() > 0,
            None => false,
        },
    }
}

/// The lock of a renderer with id `id` committed to a URL whose origin is
/// `o`: a valid tuple origin is its own lock; an opaque origin becomes
/// `Opaque(id)`; anything else is refused.
pub open spec fn lock_of_origin(o: clazel_origin::spec::Origin, id: nat) -> Option<clazel_origin::spec::Origin> {
    match o {
        clazel_origin::spec::Origin::Opaque(_) => Some(clazel_origin::spec::Origin::Opaque(id)),
        clazel_origin::spec::Origin::Tuple { .. } => if valid_tuple_origin(o) { Some(o) } else { None },
    }
}

/// The lock of renderer `id` committed to `url`, if the kernel accepts the
/// URL.
///
/// Item 7.16: never one whose scheme is `javascript` ([`UrlFns::is_javascript`]).
pub open spec fn lock_of_url(urls: UrlFns, url: Seq<u32>, id: nat) -> Option<clazel_origin::spec::Origin> {
    if (urls.is_javascript)(url) {
        None
    } else {
        match (urls.origin_of)(url) {
            Some(o) => lock_of_origin(o, id),
            None => None,
        }
    }
}

/// The scheme of a tuple lock (empty for an opaque one).
pub open spec fn lock_scheme(lock: clazel_origin::spec::Origin) -> Seq<u32> {
    match lock {
        clazel_origin::spec::Origin::Tuple { scheme, .. } => scheme,
        clazel_origin::spec::Origin::Opaque(_) => seq![],
    }
}

/// The canonicalized host of a tuple lock.
pub open spec fn lock_host(lock: clazel_origin::spec::Origin) -> Option<clazel_cookie::matching::spec::CanonicalHost> {
    match lock {
        clazel_origin::spec::Origin::Tuple { host, .. } => clazel_cookie::matching::spec::canonicalize_a_host_name(Some(host)),
        clazel_origin::spec::Origin::Opaque(_) => None,
    }
}

/// The lock's host is itself a public suffix (over the Public Suffix List
/// `rules`), e.g. `co.uk` or `github.io`. An IP address is not one.
pub open spec fn lock_on_public_suffix(rules: Seq<clazel_psl::spec::Rule>, lock: clazel_origin::spec::Origin) -> bool {
    match lock_host(lock) {
        Some(h) => !h.is_ip_address && clazel_cookie::storage::spec::is_public_suffix_string(rules, h.name),
        None => false,
    }
}

/// HTML's "cookie-averse `Document` object": the document's URL's scheme is
/// not an HTTP(S) scheme (see the modelling choices for why this is a
/// property of the lock), **or the document is on a public-suffix host**
/// (a modelling choice that fills no gap in HTML: Chrome and Firefox do the
/// same, and it keeps RFC 6265bis §5.7 step 16 from reading across cookie
/// roots).
pub open spec fn cookie_averse(rules: Seq<clazel_psl::spec::Rule>, lock: clazel_origin::spec::Origin) -> bool {
    cookie_averse_given(lock, lock_on_public_suffix(rules, lock))
}

/// [`cookie_averse`] given whether the lock's host is a public suffix (split
/// out so that the condition can be evaluated without the host parser).
pub open spec fn cookie_averse_given(lock: clazel_origin::spec::Origin, on_public_suffix: bool) -> bool {
    !(lock is Tuple && (lock_scheme(lock) == clazel_url::url::spec::http_str() || lock_scheme(lock)
        == clazel_url::url::spec::https_str()) && !on_public_suffix)
}

/// The request URL of a `document.cookie` call by a renderer: the lock's
/// scheme and host, and the committed URL's path. Nothing else.
pub open spec fn request_url_of(urls: UrlFns, r: Renderer) -> clazel_cookie::storage::spec::RequestUrl {
    clazel_cookie::storage::spec::RequestUrl {
        scheme: clazel_cookie::matching::spec::narrow(lock_scheme(r.lock)),
        host: lock_host(r.lock),
        path: (urls.path_of)(r.url),
    }
}

/// The request context of a `document.cookie` call: a "non-HTTP" API of a
/// top-level document whose "site for cookies" and top-level origin are the
/// lock.
pub open spec fn document_context(lock: clazel_origin::spec::Origin) -> clazel_cookie::storage::spec::RequestContext {
    clazel_cookie::storage::spec::RequestContext::NonHttp(clazel_cookie::storage::spec::DocumentCall { site_for_cookies: lock, top_level_origin: lock })
}

// ---------------------------------------------------------------------
// Looking renderers up.
// ---------------------------------------------------------------------

/// The index of the first renderer from `i` on with id `id`.
pub open spec fn find_by_id(rs: Seq<Renderer>, id: nat, i: nat) -> Option<int>
    decreases rs.len() - i,
{
    if i >= rs.len() {
        None
    } else if rs[i as int].id == id {
        Some(i as int)
    } else {
        find_by_id(rs, id, i + 1)
    }
}

/// The index of the first renderer from `i` on in tab `tab`.
pub open spec fn find_by_tab(rs: Seq<Renderer>, tab: nat, i: nat) -> Option<int>
    decreases rs.len() - i,
{
    if i >= rs.len() {
        None
    } else if rs[i as int].tab == tab {
        Some(i as int)
    } else {
        find_by_tab(rs, tab, i + 1)
    }
}

/// The index of the first connection from `i` on with id `id`.
pub open spec fn find_conn(cs: Seq<Connection>, id: nat, i: nat) -> Option<int>
    decreases cs.len() - i,
{
    if i >= cs.len() {
        None
    } else if cs[i as int].id == id {
        Some(i as int)
    } else {
        find_conn(cs, id, i + 1)
    }
}

// ---------------------------------------------------------------------
// Web Storage (HTML §12.2.1).
// ---------------------------------------------------------------------

/// The most octets of keys and values one origin's map may hold.
pub open spec fn max_storage_size() -> nat {
    5242880
}

/// The octets of the keys and values of the first `n` entries.
pub open spec fn entries_size(list: Seq<StorageEntry>, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > list.len() {
        0
    } else {
        entries_size(list, (n - 1) as nat) + list[n - 1].key.len() + list[n - 1].value.len()
    }
}

/// The map fits the quota.
pub open spec fn within_quota(list: Seq<StorageEntry>) -> bool {
    entries_size(list, list.len()) <= max_storage_size()
}

/// The index of the entry with key `key`, searching from `i`.
pub open spec fn find_key(list: Seq<StorageEntry>, key: Seq<u8>, i: nat) -> Option<int>
    decreases list.len() - i,
{
    if i >= list.len() {
        None
    } else if list[i as int].key == key {
        Some(i as int)
    } else {
        find_key(list, key, i + 1)
    }
}

/// The map of `lock` (empty if it has none).
pub open spec fn storage_of(s: State, lock: clazel_origin::spec::Origin) -> Seq<StorageEntry> {
    if s.storage.dom().contains(lock) {
        s.storage[lock]
    } else {
        seq![]
    }
}

/// `s` with the map of `lock` replaced by `list` (an empty map is removed).
pub open spec fn set_storage(s: State, lock: clazel_origin::spec::Origin, list: Seq<StorageEntry>) -> State {
    State { storage: if list.len() == 0 { s.storage.remove(lock) } else { s.storage.insert(lock, list) }, ..s }
}

/// A `localStorage` call by renderer `r` on a tuple lock, and what the
/// kernel does with it, given the call as a function of the map (HTML
/// §12.2.1). `m` is the renderer-to-kernel message.
pub open spec fn storage_call(s: State, r: Renderer, m: clazel_ipc::message::spec::Message) -> (State, Seq<Output>) {
    let list = storage_of(s, r.lock);
    match m {
        // getItem(key): "1. If this's map[key] does not exist, then return
        // null. 2. Return this's map[key]."
        clazel_ipc::message::spec::Message::StorageGetItem { key } => match find_key(list, key, 0) {
            None => (s, reply(r, clazel_ipc::message::spec::Message::StorageValue { value: None })),
            Some(i) => (s, reply(r, clazel_ipc::message::spec::Message::StorageValue { value: Some(list[i].value) })),
        },
        // setItem(key, value): "1. Let oldValue be null. 2. Let reorder be
        // true. 3. If this's map[key] exists: 3.1. Set oldValue to this's
        // map[key]. 3.2. If oldValue is value, then return. 3.3. Set
        // reorder to false. 4. If value cannot be stored, then throw a
        // QuotaExceededError. 5. Set this's map[key] to value. 6. If reorder
        // is true, then reorder this's map. 7. Broadcast [...]" (a new key
        // goes last; broadcast is not modelled.)
        clazel_ipc::message::spec::Message::StorageSetItem { key, value } => match find_key(list, key, 0) {
            Some(i) => if list[i].value == value {
                (s, seq![])
            } else {
                let new_list = list.update(i, StorageEntry { key, value });
                if within_quota(new_list) {
                    (set_storage(s, r.lock, new_list), seq![])
                } else {
                    (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_quota() }))
                }
            },
            None => {
                let new_list = list.push(StorageEntry { key, value });
                if within_quota(new_list) {
                    (set_storage(s, r.lock, new_list), seq![])
                } else {
                    (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_quota() }))
                }
            },
        },
        // removeItem(key): "1. If this's map[key] does not exist, then
        // return. 2. Set oldValue to this's map[key]. 3. Remove this's
        // map[key]. 4. Broadcast [...]"
        clazel_ipc::message::spec::Message::StorageRemoveItem { key } => match find_key(list, key, 0) {
            None => (s, seq![]),
            Some(i) => (set_storage(s, r.lock, list.remove(i)), seq![]),
        },
        // clear(): "1. If this's map is empty, then return. 2. Clear this's
        // map. 3. Broadcast [...]"
        clazel_ipc::message::spec::Message::StorageClear => (set_storage(s, r.lock, seq![]), seq![]),
        // key(index): "1. If index is greater than or equal to this's map's
        // size, then return null. 2. Let keys be the result of running get
        // the keys on this's map. 3. Return keys[index]."
        clazel_ipc::message::spec::Message::StorageKey { index } => if index as int >= list.len() {
            (s, reply(r, clazel_ipc::message::spec::Message::StorageValue { value: None }))
        } else {
            (s, reply(r, clazel_ipc::message::spec::Message::StorageValue { value: Some(list[index as int].key) }))
        },
        // length: "The length getter steps are to return this's map's size."
        clazel_ipc::message::spec::Message::StorageLength => (s, reply(r, clazel_ipc::message::spec::Message::StorageLengthValue { length: list.len() as u64 })),
        // Not a storage call.
        _ => (s, seq![]),
    }
}

// ---------------------------------------------------------------------
// The events.
// ---------------------------------------------------------------------

/// The renderer `old` of tab `tab`, at index `i`, commits the document `doc`
/// at `url`: the shared body of a successful navigation
/// ([`commit_navigation`]: the final URL and the response) and, as item 2.11 states it, what a navigation
/// does to the renderers. The renderer is committed and no longer navigating.
pub open spec fn navigate_tab(urls: UrlFns, s: State, tab: nat, url: Seq<u32>, doc: Document) -> (State, Seq<Output>) {
    match find_by_tab(s.renderers, tab, 0) {
        // No such tab (or its renderer has exited): nothing to navigate.
        None => (s, seq![]),
        Some(i) => {
            let old = s.renderers[i];
            match lock_of_url(urls, url, s.next_id) {
                // A URL that does not parse, or has no lock: ignored.
                None => (s, seq![]),
                Some(lock) => if lock is Tuple && lock == old.lock {
                    // The same origin: the renderer stays and commits again.
                    let r = Renderer { url, pending: None, committed: true, ..old };
                    // Item 5.19: the old document's sub-fetches end.
                    (State {
                        renderers: s.renderers.update(i, r),
                        subfetches: end_subfetches(s.subfetches, old.id, old.lock),
                        subcounts: new_document_counts(s.subcounts, old.id, old.lock),
                        // Item 7.16: the new document's URL is the one
                        // committed, not the old one's `pushState` URL.
                        doc_urls: forget_doc_url(s.doc_urls, old.id, old.lock),
                        // The new document has no user activation.
                        acts: forget_activation(s.acts, old.id, old.lock),
                        ..s
                    }, seq![
                        Output::ToRenderer { id: old.id, bytes: commit_frames(url, doc) },
                    ])
                } else {
                    // A different origin: one renderer, one origin. A new
                    // renderer in the tab, the old one killed.
                    let id = s.next_id;
                    let r = Renderer { committed: true, id, tab, url, lock, pending: None };
                    (
                        State { renderers: s.renderers.update(i, r), next_id: id + 1, titles: forget_title(s.titles, old.id, old.lock), ..s },
                        replace_outputs(old.id, id, find_viewport(s.viewports, tab, 0), commit_frames(url, doc)),
                    )
                },
            }
        },
    }
}

/// `NavigateTab(tab, url)` (and a renderer's `Navigate`): the tab's renderer
/// starts navigating to `url`, which starts the fetch (item 3.7). The
/// renderer, its URL and its lock are unchanged; a navigation already in
/// flight is replaced, and its connections are closed.
///
/// The fetch is item 3.6's `start` at the URL the fetch's parser gives. Its
/// actions are carried out as those of a step are ([`carry_out`]): `Connect`
/// for the first request, or `Fail(NotFetched)` for a URL the transducer
/// does not fetch.
pub open spec fn begin_navigation(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    tab: nat,
    url: Seq<u32>,
    req: clazel_fetch::request::spec::Req,
) -> (State, Seq<Output>) {
    match find_by_tab(s.renderers, tab, 0) {
        // No such tab (or its renderer has exited): nothing to navigate.
        None => (s, seq![]),
        Some(i) => match lock_of_url(urls, url, s.next_id) {
            // A URL that does not parse, or has no lock: ignored.
            None => (s, seq![]),
            Some(_) => {
                let (s0, closes) = close_tab_conns(s, tab);
                let old = s0.renderers[i];
                match (fetch.parse)(url) {
                    // A URL the fetch's parser does not accept.
                    None => {
                        let (s1, out) = fail_navigation(s0, i, old, error_bad_url());
                        (s1, closes + out)
                    },
                    Some(parsed) => {
                        let (fs, actions) = clazel_fetch::transducer::spec::start_req(parsed, req);
                        let nav = Navigation { url, fetch: fs, partition: crate::domain::domain_of_renderer(rules, old) };
                        let s1 = State { renderers: s0.renderers.update(i, Renderer { pending: Some(nav), ..old }), ..s0 };
                        let (s2, out) = carry_out(urls, s1, tab, nav.partition, None, actions);
                        (s2, closes + out)
                    },
                }
            },
        },
    }
}

/// The request a `Submit` of renderer `r` makes (item 6.16): `GET` with no
/// content type and no body, or `POST` with a body (an empty body is a body)
/// of at most [`clazel_fetch::request::spec::max_request_body`] octets and the
/// message's content type; `None` for any other method or shape. The
/// initiator is the renderer's lock, the origin of its committed document
/// (HTML §4.10.22.3 step 22: the form's node document is the source
/// browsing context's active document), so a cross-site `POST` carries no
/// `SameSite=Lax` or `Strict` cookie and its `Origin` is the lock's
/// serialization. The redirect-taint starts false.
pub open spec fn submit_request(r: Renderer, method: Seq<u8>, content_type: Seq<u8>, body: Seq<u8>) -> Option<clazel_fetch::request::spec::Req> {
    if method == clazel_fetch::request::spec::lit_get() {
        if content_type.len() == 0 && body.len() == 0 {
            Some(clazel_fetch::request::spec::Req { method: method, body: None, initiator: Some(r.lock), origin_tainted: false, headers: seq![], cors: false })
        } else {
            None
        }
    } else if method == clazel_fetch::request::spec::lit_post() {
        if clazel_fetch::request::spec::body_len_ok(body.len()) {
            Some(
                clazel_fetch::request::spec::Req {
                    method: method,
                    body: Some(clazel_fetch::request::spec::Payload { content_type: content_type, bytes: body }),
                    initiator: Some(r.lock),
                    origin_tainted: false,
                    headers: seq![],
                    cors: false,
                },
            )
        } else {
            None
        }
    } else {
        None
    }
}

/// `Submit { url, method, content_type, body }` (item 6.16) of renderer
/// `r`: [`submit_request`], and the URL resolved and locked as a `Navigate`'s
/// is, then [`begin_navigation`] of the sender's own tab with that request.
/// A request or URL the kernel cannot use is answered to the sender with
/// `Error` code 3 ([`error_bad_url`]) and nothing starts. The body octets
/// are the message's; nothing else in the state can reach the wire as a
/// body (`theorem_body_from_requester`).
pub open spec fn submit(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    r: Renderer,
    url: Seq<u8>,
    method: Seq<u8>,
    content_type: Seq<u8>,
    body: Seq<u8>,
) -> (State, Seq<Output>) {
    match submit_request(r, method, content_type, body) {
        None => (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_bad_url() })),
        Some(req) => match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
            None => (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_bad_url() })),
            Some(relative) => match (urls.resolve)(r.url, relative) {
                None => (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_bad_url() })),
                Some(resolved) => if lock_of_url(urls, resolved, s.next_id) is None {
                    (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_unlocked(urls, resolved) }))
                } else {
                    begin_navigation(rules, urls, fetch, s, r.tab, resolved, req)
                },
            },
        },
    }
}

/// `OpenTab(url, script)`: a new tab with a new renderer, locked to the
/// URL's origin. With a script, the renderer commits the URL at once with
/// the script (kind 1); without one, it starts uncommitted and its tab starts
/// the fetch of the URL ([`begin_navigation`]), which commits it when it
/// completes.
pub open spec fn open_tab(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    url: Seq<u32>,
    script: Option<Seq<u8>>,
) -> (State, Seq<Output>) {
    let id = s.next_id;
    match lock_of_url(urls, url, id) {
        None => (s, seq![]),
        Some(lock) => match script {
            Some(script) => (
                State { renderers: s.renderers.push(Renderer { committed: true, id, tab: id, url, lock, pending: None }), next_id: id + 1, ..s },
                seq![
                    Output::Spawn { id, policy: Policy::Gpu },
                    Output::Spawn { id, policy: Policy::Renderer },
                    Output::ToRenderer { id, bytes: commit_frames(url, script_document(script)) },
                ],
            ),
            None => {
                let s1 = State { renderers: s.renderers.push(Renderer { committed: false, id, tab: id, url, lock, pending: None }), next_id: id + 1, ..s };
                let (s2, out) = begin_navigation(rules, urls, fetch, s1, id, url, clazel_fetch::request::spec::get_req());
                (s2, seq![Output::Spawn { id, policy: Policy::Gpu }, Output::Spawn { id, policy: Policy::Renderer }] + out)
            },
        },
    }
}

// ---------------------------------------------------------------------
// The fetch's answer (item 3.7).
// ---------------------------------------------------------------------

/// Whether the host of a request URL is a public suffix (an IP address is
/// not one; no host is not).
pub open spec fn store_on_public_suffix(rules: Seq<clazel_psl::spec::Rule>, url: clazel_cookie::storage::spec::RequestUrl) -> bool {
    match url.host {
        Some(h) => !h.is_ip_address && clazel_cookie::storage::spec::is_public_suffix_string(rules, h.name),
        None => false,
    }
}

/// [`store_allowed`] given whether the host is a public suffix (split out so
/// that the condition can be evaluated without the Public Suffix List).
pub open spec fn store_allowed_given(url: clazel_cookie::storage::spec::RequestUrl, on_public_suffix: bool) -> bool {
    match url.host {
        Some(h) => h.name.len() > 0 && !on_public_suffix,
        None => false,
    }
}

/// A response's `Set-Cookie` line is stored only for a request with a
/// non-empty host that is not a public suffix (see the modelling choices).
pub open spec fn store_allowed(rules: Seq<clazel_psl::spec::Rule>, url: clazel_cookie::storage::spec::RequestUrl) -> bool {
    store_allowed_given(url, store_on_public_suffix(rules, url))
}

/// The jar after one `Set-Cookie` line of a response: "act as it would when
/// receiving a set-cookie-string for the request's URL" (RFC 6265bis §5.7
/// through `store_a_set_cookie_string`, with the request's HTTP context), if
/// it is [`store_allowed`]; otherwise unchanged.
pub open spec fn store_one(rules: Seq<clazel_psl::spec::Rule>, jar: Seq<clazel_cookie::storage::spec::Cookie>, st: HttpStore, now: int) -> Seq<clazel_cookie::storage::spec::Cookie> {
    if store_allowed(rules, st.url) {
        clazel_cookie::storage::spec::store_a_set_cookie_string(rules, jar, st.line, st.url, st.ctx, now)
    } else {
        jar
    }
}

/// The jar after one jar operation of the transducer: `Retrieved` is RFC
/// 6265bis §5.8.3 step 5's update and the eviction of expired cookies
/// (`jar_after_retrieval`); `Stored` is §5.7 storage of one `Set-Cookie` line
/// ([`store_one`]: only if [`store_allowed`]).
pub open spec fn apply_net_op(rules: Seq<clazel_psl::spec::Rule>, jar: Seq<clazel_cookie::storage::spec::Cookie>, op: clazel_fetch::transducer::spec::JarOp) -> Seq<clazel_cookie::storage::spec::Cookie> {
    match op {
        clazel_fetch::transducer::spec::JarOp::Retrieved { url, ctx, now } => clazel_cookie::storage::spec::jar_after_retrieval(rules, jar, url, ctx, now),
        clazel_fetch::transducer::spec::JarOp::Stored { line, url, ctx, now } => store_one(rules, jar, HttpStore { line, url, ctx }, now),
    }
}

/// The jar after the jar operations of one transducer step, in order.
pub open spec fn apply_net_ops(rules: Seq<clazel_psl::spec::Rule>, jar: Seq<clazel_cookie::storage::spec::Cookie>, ops: Seq<clazel_fetch::transducer::spec::JarOp>) -> Seq<clazel_cookie::storage::spec::Cookie>
    decreases ops.len(),
{
    if ops.len() == 0 {
        jar
    } else {
        apply_net_ops(rules, apply_net_op(rules, jar, ops[0]), ops.drop_first())
    }
}

/// The navigation of renderer `old` (at index `i`) ends without a commit:
/// the renderer stays, no longer navigating, and is sent an `Error`.
pub open spec fn fail_navigation(s: State, i: int, old: Renderer, code: u64) -> (State, Seq<Output>) {
    (State { renderers: s.renderers.update(i, Renderer { pending: None, ..old }), ..s }, reply(old, clazel_ipc::message::spec::Message::Error { code }))
}

/// Whether every code point of `s` is a Unicode scalar value: the same as
/// `clazel_encoding::utf8::spec::all_scalar_values` (`lemma_scalar_url`),
/// written by recursion so that Verus can evaluate it on a concrete string.
pub open spec fn scalar_url(s: Seq<u32>) -> bool
    decreases s.len(),
{
    s.len() == 0 || (clazel_encoding::utf8::spec::is_scalar_value(s[0]) && scalar_url(s.drop_first()))
}

// ---------------------------------------------------------------------
// Connections (item 3.7).
// ---------------------------------------------------------------------

/// `conns` without the connections of `tab`.
pub open spec fn without_tab(conns: Seq<Connection>, tab: nat) -> Seq<Connection> {
    conns.filter(|c: Connection| c.tab != tab)
}

/// `conns` without the connection `id`.
pub open spec fn without_conn(conns: Seq<Connection>, id: nat) -> Seq<Connection> {
    conns.filter(|c: Connection| c.id != id)
}

/// `Close` for each connection of `tab`, in order.
pub open spec fn closes_of_tab(conns: Seq<Connection>, tab: nat) -> Seq<Output>
    decreases conns.len(),
{
    if conns.len() == 0 {
        seq![]
    } else {
        (if conns[0].tab == tab {
            seq![Output::Close { conn: conns[0].id }]
        } else {
            seq![]
        }) + closes_of_tab(conns.drop_first(), tab)
    }
}

/// Every connection of `tab` is closed: the navigation that owned them is
/// over, replaced, or gone with its renderer.
pub open spec fn close_tab_conns(s: State, tab: nat) -> (State, Seq<Output>) {
    (State { conns: without_tab(s.conns, tab), ..s }, closes_of_tab(s.conns, tab))
}

/// **The one decision about reusing a connection.** The connection a
/// transducer `Connect` to `endpoint` is carried by, for the navigation of
/// `tab` in `partition`: `Some(id)` is an open connection to use instead of
/// a new one, `None` a new one. Today it is always `None`: each request
/// opens its own connection and carries `Connection: close` (item 3.6), so a
/// connection is used by one tab for one request. HTTP/1.1 keep-alive,
/// HTTP/2 multiplexing and coalescing are changes to this function and to
/// nothing else in the state machine: a connection it returns must be of
/// `partition` (so of one domain), and the ownership and noninterference
/// theorems are then restated over that.
pub open spec fn choose_connection(s: State, tab: nat, partition: crate::domain::Domain, endpoint: Endpoint) -> Option<nat> {
    None
}

/// A transducer `Connect` to `endpoint` for `tab`: the connection that
/// carries it and, if it is new, its record and the `Connect` output.
pub open spec fn open_connection(s: State, tab: nat, partition: crate::domain::Domain, endpoint: Endpoint) -> (State, nat, Seq<Output>) {
    match choose_connection(s, tab, partition, endpoint) {
        Some(id) => (s, id, seq![]),
        None => {
            let id = s.next_conn;
            (
                State { conns: s.conns.push(Connection { id, tab, endpoint, partition }), next_conn: id + 1, ..s },
                id,
                seq![Output::Connect { conn: id, host: endpoint.host, port: endpoint.port, tls: endpoint.tls }],
            )
        },
    }
}

/// The navigation of `tab` ends with the document `doc` at the final URL
/// `href`: its connections are closed, then, if `href` is a string of
/// Unicode scalar values with a lock, the tab's renderer commits it
/// ([`navigate_tab`]); otherwise the navigation fails with [`error_bad_url`].
pub open spec fn commit_navigation(urls: UrlFns, s: State, tab: nat, href: Seq<u32>, doc: Document) -> (State, Seq<Output>) {
    let (s1, closes) = close_tab_conns(s, tab);
    match find_by_tab(s1.renderers, tab, 0) {
        None => (s1, closes),
        Some(i) => {
            let (s2, out) = if scalar_url(href) && lock_of_url(urls, href, s1.next_id) is Some {
                navigate_tab(urls, s1, tab, href, doc)
            } else {
                fail_navigation(s1, i, s1.renderers[i], error_bad_url())
            };
            (s2, closes + out)
        },
    }
}

/// The navigation of `tab` fails with `code`: its connections are closed and
/// the renderer stays, with an `Error`.
pub open spec fn abort_navigation(s: State, tab: nat, code: u64) -> (State, Seq<Output>) {
    let (s1, closes) = close_tab_conns(s, tab);
    match find_by_tab(s1.renderers, tab, 0) {
        None => (s1, closes),
        Some(i) => {
            let (s2, out) = fail_navigation(s1, i, s1.renderers[i], code);
            (s2, closes + out)
        },
    }
}

/// What the kernel does for the `actions` the transducer gave the navigation
/// of `tab` (of partition `partition`), in order, to the state `s` (whose jar
/// and navigation are already updated). `cur` is the connection the actions
/// apply to: the event's connection, the one just opened after a `Connect`,
/// none after a `Close`.
///
/// - `Connect`: [`open_connection`]; the actions after it are for the
///   connection it returns;
/// - `Send(bytes)`: `Send { conn: cur, bytes }`, the bytes unchanged;
/// - `Close`: `Close { conn: cur }`, and `cur` leaves the table;
/// - `Done { url, response }`: the navigation commits ([`commit_navigation`])
///   `url` serialized by the URL Standard's URL serializer (§4.5, exclude
///   fragment false) with the response's document ([`response_document`]);
/// - `Fail(_)`: the navigation fails with [`error_fetch`]
///   ([`abort_navigation`]).
///
/// `Done` and `Fail` end the actions (the transducer gives nothing after
/// them).
pub open spec fn carry_out(urls: UrlFns, s: State, tab: nat, partition: crate::domain::Domain, cur: Option<nat>, actions: Seq<NetAction>) -> (State, Seq<Output>)
    decreases actions.len(),
{
    if actions.len() == 0 {
        (s, seq![])
    } else {
        let rest = actions.drop_first();
        match actions[0] {
            clazel_fetch::transducer::spec::Action::Connect { host, port, tls } => {
                let (s1, id, out) = open_connection(s, tab, partition, Endpoint { host, port, tls });
                let (s2, out2) = carry_out(urls, s1, tab, partition, Some(id), rest);
                (s2, out + out2)
            },
            clazel_fetch::transducer::spec::Action::Send(bytes) => match cur {
                Some(c) => {
                    let (s1, out) = carry_out(urls, s, tab, partition, cur, rest);
                    (s1, seq![Output::Send { conn: c, bytes }] + out)
                },
                None => carry_out(urls, s, tab, partition, cur, rest),
            },
            clazel_fetch::transducer::spec::Action::Close => match cur {
                Some(c) => {
                    let (s1, out) = carry_out(urls, State { conns: without_conn(s.conns, c), ..s }, tab, partition, None, rest);
                    (s1, seq![Output::Close { conn: c }] + out)
                },
                None => carry_out(urls, s, tab, partition, cur, rest),
            },
            clazel_fetch::transducer::spec::Action::Done { url, response } => commit_navigation(
                urls,
                s,
                tab,
                clazel_url::url::spec::url_serializer(url, false),
                response_document(response),
            ),
            clazel_fetch::transducer::spec::Action::Fail(_) => abort_navigation(s, tab, error_fetch()),
        }
    }
}

/// The navigation a `Net` event for connection `conn` is about: the
/// connection, the index of its tab's renderer and that renderer's navigation.
/// `None` if the connection is not open, its tab has gone, or its tab is not
/// navigating.
pub open spec fn net_target(s: State, conn: nat) -> Option<(Connection, int, Navigation)> {
    match find_conn(s.conns, conn, 0) {
        None => None,
        Some(ci) => match find_by_tab(s.renderers, s.conns[ci].tab, 0) {
            None => None,
            Some(i) => match s.renderers[i].pending {
                None => None,
                Some(nav) => Some((s.conns[ci], i, nav)),
            },
        },
    }
}

/// The transducer's step for `input` on a navigation, with the kernel's jar
/// and time: item 3.6's `step`, its next state, actions and jar operations.
pub open spec fn net_transducer_step(fetch: FetchFns, s: State, nav: Navigation, input: NetInput) -> (FetchState, Seq<NetAction>, Seq<clazel_fetch::transducer::spec::JarOp>) {
    clazel_fetch::transducer::spec::step(fetch.http, fetch.urls, nav.fetch, input, s.jar, s.now)
}

/// `Net { conn, input }`: see the modelling choices. If the connection is
/// open and its tab is navigating, the kernel steps the transducer of the
/// navigation with its jar and the time, applies the jar operations to its
/// jar, and carries out the actions on the connections; otherwise the event is
/// ignored.
pub open spec fn net(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, conn: nat, input: NetInput) -> (State, Seq<Output>) {
    match net_target(s, conn) {
        None => (s, seq![]),
        Some((c, i, nav)) => {
            let (fs, actions, ops) = net_transducer_step(fetch, s, nav, input);
            // The peer closing a connection, or it failing, ends it: the
            // kernel forgets it before anything else (a `Close` the transducer
            // asks for after it is then harmless to the shell).
            let conns = if input is Closed || input is Error {
                without_conn(s.conns, conn)
            } else {
                s.conns
            };
            let s1 = State {
                jar: apply_net_ops(rules, s.jar, ops),
                conns,
                renderers: s.renderers.update(i, Renderer { pending: Some(Navigation { fetch: fs, ..nav }), ..s.renderers[i] }),
                ..s
            };
            carry_out(urls, s1, c.tab, nav.partition, Some(conn), actions)
        },
    }
}

/// `Tick(time)`.
pub open spec fn tick(s: State, time: int) -> (State, Seq<Output>) {
    let now = if time > s.now { time } else { s.now };
    // Item 7.16: every activation has one tick fewer left.
    (State { jar: clazel_cookie::storage::spec::evict_expired(s.jar, now), now, acts: age_activations(s.acts), ..s }, seq![])
}

/// `RendererExited(id)`: the renderer and its tab are gone, and the
/// connections of its navigation are closed.
pub open spec fn renderer_exited(s: State, id: nat) -> (State, Seq<Output>) {
    match find_by_id(s.renderers, id, 0) {
        None => (s, seq![]),
        Some(i) => {
            let (s0, closes) = close_tab_conns(s, s.renderers[i].tab);
            (State { renderers: s.renderers.remove(i), titles: forget_title(s.titles, s.renderers[i].id, s.renderers[i].lock), ..s0 }, closes)
        },
    }
}

// ---------------------------------------------------------------------
// Surfaces, viewports and input (phase-5.md item 5.18).
// ---------------------------------------------------------------------

/// The number of buffers in a GPU process's ring: ids 0 to 2 (see the
/// modelling choices).
pub open spec fn ring_size() -> u64 {
    3
}

/// The viewport of a tab the host never sized: nothing but an empty frame
/// fits it.
pub open spec fn no_viewport() -> Viewport {
    Viewport { width: 0, height: 0, scale: 1 }
}

/// The viewport of `tab` among `vs`, searching from `i`.
pub open spec fn find_viewport(vs: Seq<TabViewport>, tab: nat, i: nat) -> Option<Viewport>
    decreases vs.len() - i,
{
    if i >= vs.len() {
        None
    } else if vs[i as int].tab == tab {
        Some(vs[i as int].viewport)
    } else {
        find_viewport(vs, tab, i + 1)
    }
}

/// The viewport of `tab` in `s`, or [`no_viewport`].
pub open spec fn viewport_of(s: State, tab: nat) -> Viewport {
    match find_viewport(s.viewports, tab, 0) {
        Some(v) => v,
        None => no_viewport(),
    }
}

/// `vs` with the viewport of `tab` set to `v`: any earlier one is removed
/// and the new one goes last.
pub open spec fn set_viewport(vs: Seq<TabViewport>, tab: nat, v: Viewport) -> Seq<TabViewport> {
    vs.filter(|x: TabViewport| x.tab != tab).push(TabViewport { tab, viewport: v })
}

/// The title of renderer `r`: the title of the first entry with its id and
/// its lock, or empty.
pub open spec fn title_of(ts: Seq<Titled>, r: Renderer) -> Seq<u8>
    decreases ts.len(),
{
    if ts.len() == 0 {
        seq![]
    } else if ts[0].id == r.id && ts[0].lock == r.lock {
        ts[0].title
    } else {
        title_of(ts.drop_first(), r)
    }
}

/// `ts` without the title of renderer `id` locked to `lock`.
pub open spec fn forget_title(ts: Seq<Titled>, id: nat, lock: clazel_origin::spec::Origin) -> Seq<Titled> {
    ts.filter(|x: Titled| !(x.id == id && x.lock == lock))
}

/// `ts` with the title of renderer `id` locked to `lock` set to `title`:
/// any earlier one is removed and the new one goes last.
pub open spec fn set_title(ts: Seq<Titled>, id: nat, lock: clazel_origin::spec::Origin, title: Seq<u8>) -> Seq<Titled> {
    forget_title(ts, id, lock).push(Titled { id, lock, title })
}

/// The URL of renderer `r`'s document (item 7.16): the URL of the first
/// entry with its id and its lock, or, if none, its committed URL.
pub open spec fn doc_url_of(ds: Seq<DocUrl>, r: Renderer) -> Seq<u32>
    decreases ds.len(),
{
    if ds.len() == 0 {
        r.url
    } else if ds[0].id == r.id && ds[0].lock == r.lock {
        ds[0].url
    } else {
        doc_url_of(ds.drop_first(), r)
    }
}

/// `ds` without the document URL of renderer `id` locked to `lock`.
pub open spec fn forget_doc_url(ds: Seq<DocUrl>, id: nat, lock: clazel_origin::spec::Origin) -> Seq<DocUrl> {
    ds.filter(|x: DocUrl| !(x.id == id && x.lock == lock))
}

/// `ds` with the document URL of renderer `id` locked to `lock` set to
/// `url`: any earlier one is removed and the new one goes last.
pub open spec fn set_doc_url(ds: Seq<DocUrl>, id: nat, lock: clazel_origin::spec::Origin, url: Seq<u32>) -> Seq<DocUrl> {
    forget_doc_url(ds, id, lock).push(DocUrl { id, lock, url })
}

/// The transient activation window (item 7.16), in clock ticks: see the
/// modelling choices.
pub open spec fn activation_window() -> nat {
    1000
}

/// An input that is a user activation (HTML §6.4.3, "activation triggering
/// input event"): a click (kind 0) or a key (kind 2), not a scroll (kind 1).
pub open spec fn is_activating_input(input: UserInput) -> bool {
    input.kind == 0 || input.kind == 2
}

/// The ticks left of renderer `r`'s activation: those of the first entry
/// with its id and its lock, or 0 if it has none.
pub open spec fn activation_left(acts: Seq<Activation>, r: Renderer) -> nat
    decreases acts.len(),
{
    if acts.len() == 0 {
        0
    } else if acts[0].id == r.id && acts[0].lock == r.lock {
        acts[0].left
    } else {
        activation_left(acts.drop_first(), r)
    }
}

/// `acts` without the activation of renderer `id` locked to `lock`.
pub open spec fn forget_activation(acts: Seq<Activation>, id: nat, lock: clazel_origin::spec::Origin) -> Seq<Activation> {
    acts.filter(|x: Activation| !(x.id == id && x.lock == lock))
}

/// `acts` with the activation of renderer `id` locked to `lock` set to
/// `left` ticks: any earlier one is removed and the new one goes last.
pub open spec fn set_activation(acts: Seq<Activation>, id: nat, lock: clazel_origin::spec::Origin, left: nat) -> Seq<Activation> {
    forget_activation(acts, id, lock).push(Activation { id, lock, left })
}

/// One tick of the clock: every activation has one fewer left (none goes
/// below 0).
pub open spec fn age_activations(acts: Seq<Activation>) -> Seq<Activation> {
    acts.map_values(|x: Activation| Activation { left: if x.left > 0 { (x.left - 1) as nat } else { 0 }, ..x })
}

/// The frame of `Viewport` for `v`.
pub open spec fn viewport_frame(v: Viewport) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::Viewport { width: v.width, height: v.height, scale: v.scale })
}

/// The frame of `GpuViewport` for `v`.
pub open spec fn gpu_viewport_frame(v: Viewport) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::GpuViewport { width: v.width, height: v.height, scale: v.scale })
}

/// The frame of `Input` for `input`.
pub open spec fn input_frame(input: UserInput) -> Seq<u8> {
    reply_frame(
        clazel_ipc::message::spec::Message::Input {
            kind: input.kind,
            x: input.x,
            y: input.y,
            negative: input.negative,
            delta: input.delta,
            key: input.key,
        },
    )
}

/// The outputs of a cross-origin navigation that replaces renderer `old`
/// with renderer `id` ([`navigate_tab`]): kill the old pair, start the new
/// GPU process and then its renderer, give both the tab's viewport if the
/// host has sized the tab, and commit.
pub open spec fn replace_outputs(old: nat, id: nat, viewport: Option<Viewport>, commit: Seq<u8>) -> Seq<Output> {
    match viewport {
        None => seq![
            Output::Kill { id: old },
            Output::Spawn { id, policy: Policy::Gpu },
            Output::Spawn { id, policy: Policy::Renderer },
            Output::ToRenderer { id, bytes: commit },
        ],
        Some(v) => seq![
            Output::Kill { id: old },
            Output::Spawn { id, policy: Policy::Gpu },
            Output::Spawn { id, policy: Policy::Renderer },
            Output::ToRenderer { id, bytes: viewport_frame(v) },
            Output::ToGpu { id, bytes: gpu_viewport_frame(v) },
            Output::ToRenderer { id, bytes: commit },
        ],
    }
}

/// The host sized the content area of `tab` (item 5.18): the tab's viewport
/// is `v`, and its renderer and GPU process are told. For a tab with no
/// renderer the viewport is only recorded.
pub open spec fn resize(s: State, tab: nat, v: Viewport) -> (State, Seq<Output>) {
    let s1 = State { viewports: set_viewport(s.viewports, tab, v), ..s };
    match find_by_tab(s.renderers, tab, 0) {
        None => (s1, seq![]),
        Some(i) => (
            s1,
            seq![
                Output::ToRenderer { id: s.renderers[i].id, bytes: viewport_frame(v) },
                Output::ToGpu { id: s.renderers[i].id, bytes: gpu_viewport_frame(v) },
            ],
        ),
    }
}

/// Phase-7.md 7.0(g): `tab` is visible, the host having given it a content
/// area ([`Event::Resize`]). See the modelling choices.
pub open spec fn tab_visible(s: State, tab: nat) -> bool {
    find_viewport(s.viewports, tab, 0) is Some
}

/// Phase-7.md 7.0(g): the host reports that renderer `id` stopped
/// responding. If `id` names a live renderer whose tab is visible, that tab
/// shows the notice; otherwise nothing. No state changes.
pub open spec fn renderer_unresponsive(s: State, id: nat) -> (State, Seq<Output>) {
    match find_by_id(s.renderers, id, 0) {
        // A renderer that ended meanwhile: ignored.
        None => (s, seq![]),
        Some(i) => if tab_visible(s, s.renderers[i].tab) {
            (s, seq![Output::NotResponding { tab: s.renderers[i].tab }])
        } else {
            (s, seq![])
        },
    }
}

/// The user's input on the content area of `tab` (item 5.18): one `Input`
/// to the tab's renderer, and no state change.
///
/// Item 7.16: a click or a key to a committed renderer is a user activation
/// of it ([`set_activation`]), recorded here and nowhere else.
pub open spec fn user_input(s: State, tab: nat, input: UserInput) -> (State, Seq<Output>) {
    match find_by_tab(s.renderers, tab, 0) {
        None => (s, seq![]),
        Some(i) => {
            let r = s.renderers[i];
            let acts = if r.committed && is_activating_input(input) {
                set_activation(s.acts, r.id, r.lock, activation_window())
            } else {
                s.acts
            };
            (State { acts, ..s }, seq![Output::ToRenderer { id: r.id, bytes: input_frame(input) }])
        },
    }
}

/// A protocol violation by renderer `id`, the renderer `s.renderers[i]`, or
/// by its GPU process (item 2.10's rule; item 5.18 for the GPU process):
/// both processes are killed, the renderer's record and title are removed,
/// and its tab is closed with its connections.
pub open spec fn kill_renderer(s: State, i: int, id: nat) -> (State, Seq<Output>) {
    let (s0, closes) = close_tab_conns(s, s.renderers[i].tab);
    (
        State { renderers: s.renderers.remove(i), titles: forget_title(s.titles, s.renderers[i].id, s.renderers[i].lock), ..s0 },
        seq![Output::Kill { id }] + closes,
    )
}

/// The message in a frame from a GPU process: `None` if the frame does not
/// decode or holds a message a GPU process may not send.
pub open spec fn decode_gpu_frame(bytes: Seq<u8>) -> Option<clazel_ipc::message::spec::Message> {
    match clazel_ipc::message::spec::decode_framed(bytes) {
        Some(m) => if clazel_ipc::message::spec::is_from_gpu(m) { Some(m) } else { None },
        None => None,
    }
}

/// A frame of `width` by `height` fits viewport `v`.
pub open spec fn fits(v: Viewport, width: u64, height: u64) -> bool {
    width <= v.width && height <= v.height
}

/// A whole frame from the GPU process paired with renderer `id` (item 5.18;
/// see the modelling choices): a `Paint` of the renderer's tab, under its
/// committed URL and title; nothing; or the pair killed.
pub open spec fn from_gpu(s: State, id: nat, bytes: Seq<u8>) -> (State, Seq<Output>) {
    match find_by_id(s.renderers, id, 0) {
        // A replaced (or never started) GPU process: dropped.
        None => (s, seq![]),
        Some(i) => {
            let r = s.renderers[i];
            match decode_gpu_frame(bytes) {
                None => kill_renderer(s, i, id),
                Some(clazel_ipc::message::spec::Message::FrameReady { buffer, width, height }) => if !r.committed || buffer >= ring_size() {
                    kill_renderer(s, i, id)
                } else if !gpu_of(s, r).running {
                    // Item 5.17c: no `GpuReady` from the current process yet,
                    // so the frame is a late one of a process that exited
                    // (or out of order): dropped.
                    (s, seq![])
                } else if fits(viewport_of(s, r.tab), width, height) {
                    (s, seq![Output::Paint { tab: r.tab, url: doc_url_of(s.doc_urls, r), title: title_of(s.titles, r), buffer, width, height }])
                } else {
                    // Drawn for a larger viewport than the tab now has.
                    (s, seq![])
                },
                // Item 5.17c: the start answer.
                Some(clazel_ipc::message::spec::Message::GpuReady { software }) => (gpu_ready(s, r, software), seq![]),
                // `GpuRefused` (item 5.17c): the refused process then exits,
                // and its exit before `GpuReady` is the refusal
                // ([`gpu_exited`]); the message itself changes nothing.
                Some(_) => (s, seq![]),
            }
        },
    }
}


// ---------------------------------------------------------------------
// The GPU crash policy (phase-5.md item 5.17c).
// ---------------------------------------------------------------------

/// The window in which GPU process exits are counted: five minutes, in the
/// kernel's seconds ([`State::now`], the host's `Tick`).
pub open spec fn gpu_window() -> int {
    300
}

/// The exits of one GPU process in one mode within [`gpu_window`] that move
/// its tab on (rules 2 and 4).
pub open spec fn gpu_exits() -> nat {
    3
}

/// The sites with hardware exits within [`gpu_window`] that put every tab in
/// software (rule 3).
pub open spec fn gpu_sites() -> nat {
    3
}

/// One renderer's GPU record (item 5.17c), tagged with its id and lock as
/// titles are. A renderer with no record has a process starting in the mode
/// every tab starts in ([`gpu_of`]).
pub struct GpuRec {
    /// The renderer.
    pub id: nat,
    /// Its lock.
    pub lock: clazel_origin::spec::Origin,
    /// Its process runs, or will run, in software.
    pub software: bool,
    /// Its current process said `GpuReady` (and has not exited since).
    pub running: bool,
    /// Not restarted: the host shows the notice (rule 4).
    pub stopped: bool,
    /// The times of its last exits in this mode, newest first: at most
    /// `gpu_exits() - 1` of them.
    pub exits: Seq<int>,
}

/// A site with a hardware exit (rule 3), and the time of its latest.
pub struct SiteExit {
    /// The site: the domain of the renderer whose GPU process exited.
    pub site: crate::domain::Domain,
    /// When.
    pub time: int,
}

/// What the crash policy keeps (item 5.17c).
pub struct GpuState {
    /// The renderers' records.
    pub recs: Seq<GpuRec>,
    /// Every tab is in software from its next start, for the rest of the run.
    pub demoted: bool,
    /// The most recent distinct sites with a hardware exit, newest first: at
    /// most `gpu_sites() - 1` of them.
    pub sites: Seq<SiteExit>,
}

/// The crash policy before anything happens.
pub open spec fn init_gpu() -> GpuState {
    GpuState { recs: seq![], demoted: false, sites: seq![] }
}

/// `then` is within [`gpu_window`] before `now` (a later `then` counts as no
/// time passed).
pub open spec fn within(then: int, now: int) -> bool {
    now - then < gpu_window()
}

/// The record of renderer `id` locked to `lock`: the first entry with both.
pub open spec fn gpu_rec_of(gs: Seq<GpuRec>, id: nat, lock: clazel_origin::spec::Origin) -> Option<GpuRec>
    decreases gs.len(),
{
    if gs.len() == 0 {
        None
    } else if gs[0].id == id && gs[0].lock == lock {
        Some(gs[0])
    } else {
        gpu_rec_of(gs.drop_first(), id, lock)
    }
}

/// `gs` with the record of `g`'s renderer set to `g`: any earlier one is
/// removed and `g` goes last.
pub open spec fn set_gpu_rec(gs: Seq<GpuRec>, g: GpuRec) -> Seq<GpuRec> {
    gs.filter(|x: GpuRec| !(x.id == g.id && x.lock == g.lock)).push(g)
}

/// The record of renderer `r` in `s`: its entry, or that of a process just
/// started: not yet running, in software exactly when every tab is.
///
/// (A renderer's first process is spawned as [`Policy::Gpu`], which the host
/// starts in software once told [`Output::GpuAllSoftware`]. So a process with
/// no record runs in software if every tab did when it was spawned; reading
/// the bit now instead differs only for a process spawned in hardware just
/// before every tab went to software, which is then taken for a software one:
/// an exit of it before `GpuReady` stops its tab instead of restarting it in
/// software, and a reload of another origin starts it again.)
pub open spec fn gpu_of(s: State, r: Renderer) -> GpuRec {
    match gpu_rec_of(s.gpu.recs, r.id, r.lock) {
        Some(g) => g,
        None => GpuRec { id: r.id, lock: r.lock, software: s.gpu.demoted, running: false, stopped: false, exits: seq![] },
    }
}

/// `s` with the record of `g`'s renderer set to `g`.
pub open spec fn with_gpu_rec(s: State, g: GpuRec) -> State {
    State { gpu: GpuState { recs: set_gpu_rec(s.gpu.recs, g), ..s.gpu }, ..s }
}

/// The policy a GPU process is started under: [`Policy::Gpu`] for hardware,
/// which the kernel asks for only while not every tab is in software.
pub open spec fn gpu_policy(software: bool) -> Policy {
    if software { Policy::GpuSoftware } else { Policy::Gpu }
}

/// `GpuReady { software }` from the GPU process of renderer `r`: its record
/// is running, and in software if the device it found is a software one (a
/// process started in software that says otherwise stays in software). A
/// process already running or stopped is not starting: ignored.
pub open spec fn gpu_ready(s: State, r: Renderer, software: bool) -> State {
    let g = gpu_of(s, r);
    if g.running || g.stopped {
        s
    } else {
        with_gpu_rec(s, GpuRec { running: true, software: g.software || software, ..g })
    }
}

/// The third exit within the window (rules 2 and 4): the record already
/// holds `gpu_exits() - 1` exits and the oldest is within the window.
pub open spec fn third_exit(g: GpuRec, now: int) -> bool {
    g.exits.len() >= gpu_exits() - 1 && within(g.exits[gpu_exits() - 2], now)
}

/// The exits after one more at `now`: it first, then the newest
/// `gpu_exits() - 2` of the old ones.
pub open spec fn noted_exits(g: GpuRec, now: int) -> Seq<int> {
    seq![now] + (if g.exits.len() > gpu_exits() - 2 { g.exits.take(gpu_exits() - 2) } else { g.exits })
}

/// Hardware exits within the window from sites other than `site` (rule 3).
pub open spec fn other_sites(sites: Seq<SiteExit>, site: crate::domain::Domain, now: int) -> Seq<SiteExit> {
    sites.filter(|x: SiteExit| x.site != site && within(x.time, now))
}

/// A hardware exit of `site` at `now` makes `gpu_sites()` sites (rule 3).
pub open spec fn site_demotes(sites: Seq<SiteExit>, site: crate::domain::Domain, now: int) -> bool {
    other_sites(sites, site, now).len() >= gpu_sites() - 1
}

/// The sites after a hardware exit of `site` at `now`: it first, then the
/// others, newest first, at most `gpu_sites() - 1` in all.
pub open spec fn note_site(sites: Seq<SiteExit>, site: crate::domain::Domain, now: int) -> Seq<SiteExit> {
    let rest = sites.filter(|x: SiteExit| x.site != site);
    seq![SiteExit { site, time: now }] + (if rest.len() > gpu_sites() - 2 { rest.take(gpu_sites() - 2) } else { rest })
}

/// Every tab to software from its next start: the bit is set, and the host
/// told once ([`Output::GpuAllSoftware`]). No running process is ended.
pub open spec fn demote_all(s: State) -> (State, Seq<Output>) {
    if s.gpu.demoted {
        (s, seq![])
    } else {
        (State { gpu: GpuState { demoted: true, ..s.gpu }, ..s }, seq![Output::GpuAllSoftware])
    }
}

/// The host's `--gpu=software` (or another domain's refusal, declassified):
/// [`demote_all`].
pub open spec fn gpu_software(s: State) -> (State, Seq<Output>) {
    demote_all(s)
}

/// A hardware exit of `site` while drawing, as the shared count sees it
/// (rule 3): the site is noted and, if it makes `gpu_sites()` sites within
/// the window, every tab goes to software. This is all another domain's such
/// exit does to what `site`'s observers share ([`Event::GpuSiteExit`]).
pub open spec fn gpu_site_exit(s: State, site: crate::domain::Domain) -> (State, Seq<Output>) {
    let flips = !s.gpu.demoted && site_demotes(s.gpu.sites, site, s.now);
    let s1 = State { gpu: GpuState { sites: note_site(s.gpu.sites, site, s.now), ..s.gpu }, ..s };
    if flips {
        demote_all(s1)
    } else {
        (s1, seq![])
    }
}

/// The outputs that start the GPU process of renderer `r` again (rule 1): a
/// new process in the given mode, and, if the tab has a viewport, the
/// viewport to both, which makes the renderer send its whole list again.
/// The host gives the new process the renderer's channel (it kept the GPU
/// process's end); the renderer's process is not touched.
pub open spec fn gpu_restart_outputs(s: State, r: Renderer, software: bool) -> Seq<Output> {
    seq![Output::Spawn { id: r.id, policy: gpu_policy(software) }] + match find_viewport(s.viewports, r.tab, 0) {
        None => seq![],
        Some(v) => seq![
            Output::ToRenderer { id: r.id, bytes: viewport_frame(v) },
            Output::ToGpu { id: r.id, bytes: gpu_viewport_frame(v) },
        ],
    }
}

/// Restart the GPU process of `r` in the given mode with these exits.
pub open spec fn gpu_restart(s: State, r: Renderer, g: GpuRec, software: bool, exits: Seq<int>) -> (State, Seq<Output>) {
    (
        with_gpu_rec(s, GpuRec { software, running: false, stopped: false, exits, ..g }),
        gpu_restart_outputs(s, r, software),
    )
}

/// Stop the GPU process of `r` (rule 4): no restart; the host draws the
/// notice.
pub open spec fn gpu_stop(s: State, r: Renderer, g: GpuRec) -> (State, Seq<Output>) {
    (with_gpu_rec(s, GpuRec { running: false, stopped: true, ..g }), seq![Output::GpuStopped { tab: r.tab, url: r.url }])
}

/// `GpuExited(id)` (item 5.17c): the GPU process of renderer `id` exited.
/// The tab keeps showing its last `Paint` (the host's), and:
///
/// - a stopped tab (not running) has no process: nothing;
/// - **before `GpuReady`, in hardware** (a refused device, a driver 5.21a's
///   sandbox kills at start): the machine's GPU is refused, so every tab goes
///   to software ([`demote_all`]) and this one restarts in software; not
///   counted by site, since no page has reached a process before
///   `GpuReady`;
/// - **before `GpuReady`, in software**: software cannot start: rule 4;
/// - **drawing in software**: the third exit within the window is rule 4;
///   otherwise rule 1, in software;
/// - **drawing in hardware**: the site is counted (rule 3, [`gpu_site_exit`]);
///   then the third exit within the window (rule 2), or every tab being in
///   software, restarts it in software with no exits recorded (a new mode
///   counts afresh); otherwise rule 1, in hardware.
pub open spec fn gpu_exited(rules: Seq<clazel_psl::spec::Rule>, s: State, id: nat) -> (State, Seq<Output>) {
    match find_by_id(s.renderers, id, 0) {
        // A replaced (or never started) GPU process: ignored.
        None => (s, seq![]),
        Some(i) => gpu_exit_of(rules, s, s.renderers[i]),
    }
}

/// [`gpu_exited`] for the live renderer `r`.
pub open spec fn gpu_exit_of(rules: Seq<clazel_psl::spec::Rule>, s: State, r: Renderer) -> (State, Seq<Output>) {
    let g = gpu_of(s, r);
    if !g.running {
        if g.stopped {
            (s, seq![])
        } else if g.software {
            gpu_stop(s, r, g)
        } else {
            let (s1, all) = demote_all(s);
            let (s2, out) = gpu_restart(s1, r, g, true, seq![]);
            (s2, all + out)
        }
    } else if g.software {
        if third_exit(g, s.now) {
            gpu_stop(s, r, g)
        } else {
            gpu_restart(s, r, g, true, noted_exits(g, s.now))
        }
    } else {
        let (s1, all) = gpu_site_exit(s, crate::domain::domain_of_renderer(rules, r));
        let (s2, out) = if third_exit(g, s.now) || s1.gpu.demoted {
            gpu_restart(s1, r, g, true, seq![])
        } else {
            gpu_restart(s1, r, g, false, noted_exits(g, s.now))
        };
        (s2, all + out)
    }
}

// ---------------------------------------------------------------------
// Style sheet fetches (phase-5.md item 5.19).
// ---------------------------------------------------------------------

/// The most sub-fetches one renderer has in flight at once.
pub open spec fn max_subfetches_at_once() -> nat {
    8
}

/// The most sub-fetches one document starts (a commit starts a new count).
pub open spec fn max_subfetches_per_document() -> nat {
    64
}

/// The most sub-fetches one renderer starts in its life (its serial numbers
/// are below this; the exec kernel's are `u64`s).
pub open spec fn max_subfetch_serial() -> nat {
    0xFFFF_FFFF_FFFF_FFFFnat
}

/// A sub-fetch fails at the first `Tick` at least this many seconds after it
/// started.
pub open spec fn subfetch_timeout() -> int {
    60
}

/// The renderer's count of sub-fetches: `serial` started in its life (the
/// next one's serial number) and `in_document` started since its last
/// commit.
pub open spec fn subcount_of(cs: Seq<SubCount>, id: nat, lock: clazel_origin::spec::Origin) -> (nat, nat)
    decreases cs.len(),
{
    if cs.len() == 0 {
        (0, 0)
    } else if cs[0].renderer == id && cs[0].lock == lock {
        (cs[0].serial, cs[0].in_document)
    } else {
        subcount_of(cs.drop_first(), id, lock)
    }
}

/// `cs` with the counts of renderer `id` locked to `lock` set.
pub open spec fn set_subcount(cs: Seq<SubCount>, id: nat, lock: clazel_origin::spec::Origin, serial: nat, in_document: nat) -> Seq<SubCount> {
    cs.filter(|c: SubCount| !(c.renderer == id && c.lock == lock)).push(SubCount { renderer: id, lock, serial, in_document })
}

/// `cs` with the document count of renderer `id` locked to `lock` back to
/// zero: a commit starts a new document.
pub open spec fn new_document_counts(cs: Seq<SubCount>, id: nat, lock: clazel_origin::spec::Origin) -> Seq<SubCount> {
    cs.map_values(|c: SubCount| if c.renderer == id && c.lock == lock { SubCount { in_document: 0, ..c } } else { c })
}

/// `fs` with the sub-fetches of renderer `id` locked to `lock` ended: a
/// commit ends the old document's sub-fetches. An ended one changes nothing
/// and sends nothing; the next `Tick` closes its connection and drops it.
pub open spec fn end_subfetches(fs: Seq<SubFetch>, id: nat, lock: clazel_origin::spec::Origin) -> Seq<SubFetch> {
    fs.map_values(|f: SubFetch| if f.renderer == id && f.lock == lock { SubFetch { ended: true, ..f } } else { f })
}

/// The number of sub-fetches of renderer `id` locked to `lock` in flight
/// (not ended).
pub open spec fn live_subfetches(fs: Seq<SubFetch>, id: nat, lock: clazel_origin::spec::Origin) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        (if fs[0].renderer == id && fs[0].lock == lock && !fs[0].ended { 1nat } else { 0nat }) + live_subfetches(fs.drop_first(), id, lock)
    }
}

/// Whether `f` is sub-fetch `serial` of renderer `id` locked to `lock`.
pub open spec fn subfetch_is(f: SubFetch, id: nat, lock: clazel_origin::spec::Origin, serial: nat) -> bool {
    f.renderer == id && f.lock == lock && f.serial == serial
}

/// The first sub-fetch `serial` of renderer `id` locked to `lock` in `fs`.
/// (The table is read by key, never by position, so that what a renderer's
/// entries say does not depend on where another domain's entries are.)
pub open spec fn subfetch_of(fs: Seq<SubFetch>, id: nat, lock: clazel_origin::spec::Origin, serial: nat) -> Option<SubFetch>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else if subfetch_is(fs[0], id, lock, serial) {
        Some(fs[0])
    } else {
        subfetch_of(fs.drop_first(), id, lock, serial)
    }
}

/// `fs` with the first sub-fetch of `f`'s key replaced by `f`.
pub open spec fn replace_subfetch(fs: Seq<SubFetch>, f: SubFetch) -> Seq<SubFetch>
    decreases fs.len(),
{
    if fs.len() == 0 {
        fs
    } else if subfetch_is(fs[0], f.renderer, f.lock, f.serial) {
        seq![f] + fs.drop_first()
    } else {
        seq![fs[0]] + replace_subfetch(fs.drop_first(), f)
    }
}

/// `fs` without the first sub-fetch of `f`'s key.
pub open spec fn drop_subfetch(fs: Seq<SubFetch>, f: SubFetch) -> Seq<SubFetch>
    decreases fs.len(),
{
    if fs.len() == 0 {
        fs
    } else if subfetch_is(fs[0], f.renderer, f.lock, f.serial) {
        fs.drop_first()
    } else {
        seq![fs[0]] + drop_subfetch(fs.drop_first(), f)
    }
}

/// Whether a request to `url` by a document locked to `lock` carries
/// credentials (5.0(h)): its URL's origin is the lock, and its cookie host is
/// the lock's host, which it has (the second holds of every same-origin URL
/// in the shipped instantiation; it is stated so that the cookies a
/// sub-fetch reads and writes are visibly the lock's, for every `FetchFns`).
/// An opaque-origin document has no host, so its requests carry none, as it
/// is cookie-averse.
pub open spec fn credentialed(fetch: FetchFns, lock: clazel_origin::spec::Origin, url: clazel_url::url::spec::Url) -> bool {
    (fetch.urls.origin)(url) == lock && ((fetch.urls.request_url)(url)).host == lock_host(lock) && lock_host(lock) is Some
}

/// The jar a sub-fetch's step is given: the kernel's if its current request
/// carries credentials, none otherwise.
pub open spec fn subfetch_jar(fetch: FetchFns, s: State, f: SubFetch) -> Seq<clazel_cookie::storage::spec::Cookie> {
    if credentialed(fetch, f.lock, f.fetch.url) {
        s.jar
    } else {
        seq![]
    }
}

/// The `StyleBody` frames of `body`, in order: consecutive pieces of at most
/// `max_style_chunk` octets, none for an empty body.
pub open spec fn style_body_frames(request: u64, body: Seq<u8>) -> Seq<u8>
    decreases body.len(),
{
    if body.len() == 0 {
        seq![]
    } else if body.len() <= clazel_ipc::message::spec::max_style_chunk() {
        reply_frame(clazel_ipc::message::spec::Message::StyleBody { request, bytes: body })
    } else {
        reply_frame(clazel_ipc::message::spec::Message::StyleBody { request, bytes: body.take(clazel_ipc::message::spec::max_style_chunk() as int) })
            + style_body_frames(request, body.skip(clazel_ipc::message::spec::max_style_chunk() as int))
    }
}

/// The frames of a fetched sheet: `StyleResponse`, the `StyleBody` frames and
/// `StyleEnd`, as one write.
pub open spec fn style_frames(request: u64, doc: Document) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::StyleResponse { request, content_type: doc.content_type }) + style_body_frames(request, doc.body)
        + reply_frame(clazel_ipc::message::spec::Message::StyleEnd { request })
}

/// The frame of `StyleFailed`.
pub open spec fn style_failed_frame(request: u64) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::StyleFailed { request })
}

/// The `ScriptBody` frames of `body`, in order: consecutive pieces of at most
/// `max_script_chunk` octets, none for an empty body (item 7.16).
pub open spec fn script_body_frames(request: u64, body: Seq<u8>) -> Seq<u8>
    decreases body.len(),
{
    if body.len() == 0 {
        seq![]
    } else if body.len() <= clazel_ipc::message::spec::max_script_chunk() {
        reply_frame(clazel_ipc::message::spec::Message::ScriptBody { request, bytes: body })
    } else {
        reply_frame(clazel_ipc::message::spec::Message::ScriptBody { request, bytes: body.take(clazel_ipc::message::spec::max_script_chunk() as int) })
            + script_body_frames(request, body.skip(clazel_ipc::message::spec::max_script_chunk() as int))
    }
}

/// The frames of a fetched script: `ScriptResponse`, the `ScriptBody` frames
/// and `ScriptEnd`, as one write (item 7.16).
pub open spec fn script_frames(request: u64, doc: Document) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::ScriptResponse { request, content_type: doc.content_type }) + script_body_frames(request, doc.body)
        + reply_frame(clazel_ipc::message::spec::Message::ScriptEnd { request })
}

/// The frame of `ScriptFailed` (item 7.16).
pub open spec fn script_failed_frame(request: u64) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::ScriptFailed { request })
}

/// The frames of a sub-fetch's response: a script's if it is a script fetch,
/// a sheet's if not.
pub open spec fn sub_frames(script: bool, request: u64, doc: Document) -> Seq<u8> {
    if script { script_frames(request, doc) } else { style_frames(request, doc) }
}

/// The frame of a sub-fetch's failure: `ScriptFailed` for a script fetch,
/// `StyleFailed` for a sheet fetch.
pub open spec fn sub_failed_frame(script: bool, request: u64) -> Seq<u8> {
    if script { script_failed_frame(request) } else { style_failed_frame(request) }
}

/// The outputs of a sub-fetch's transducer actions, on connection `hop` of
/// sub-fetch `serial` of renderer `id`: the connection the last `Connect`
/// gave, the outputs, and the frames to the renderer if the fetch ended
/// (`Done` or `Fail`; nothing after it is read).
pub open spec fn sub_actions(id: nat, serial: nat, request: u64, script: bool, hop: nat, actions: Seq<NetAction>) -> (nat, Seq<Output>, Option<Seq<u8>>)
    decreases actions.len(),
{
    if actions.len() == 0 {
        (hop, seq![], None)
    } else {
        let rest = actions.drop_first();
        match actions[0] {
            clazel_fetch::transducer::spec::Action::Connect { host, port, tls } => {
                let (h, out, end) = sub_actions(id, serial, request, script, hop + 1, rest);
                (h, seq![Output::SubConnect { renderer: id, serial, hop: hop + 1, host, port, tls }] + out, end)
            },
            clazel_fetch::transducer::spec::Action::Send(bytes) => {
                let (h, out, end) = sub_actions(id, serial, request, script, hop, rest);
                (h, seq![Output::SubSend { renderer: id, serial, hop, bytes }] + out, end)
            },
            clazel_fetch::transducer::spec::Action::Close => {
                let (h, out, end) = sub_actions(id, serial, request, script, hop, rest);
                (h, seq![Output::SubClose { renderer: id, serial, hop }] + out, end)
            },
            clazel_fetch::transducer::spec::Action::Done { url, response } => (hop, seq![], Some(sub_frames(script, request, response_document(response)))),
            clazel_fetch::transducer::spec::Action::Fail(_) => (hop, seq![], Some(sub_failed_frame(script, request))),
        }
    }
}

/// `fs` with `f` (by key) replaced, or dropped if the fetch ended; and the
/// outputs, the frames to the renderer last.
pub open spec fn sub_finish(fs: Seq<SubFetch>, f: SubFetch, out: Seq<Output>, end: Option<Seq<u8>>) -> (Seq<SubFetch>, Seq<Output>) {
    match end {
        None => (replace_subfetch(fs, f), out),
        Some(frames) => (drop_subfetch(fs, f), out + seq![Output::ToRenderer { id: f.renderer, bytes: frames }]),
    }
}

/// A committed renderer's `FetchStyle { request, url }` (item 5.19) or
/// `FetchScript { request, url }` (item 7.16, `script` true): refused with
/// `StyleFailed` (`ScriptFailed`) past a limit or for a URL that does not
/// decode, resolve or parse; otherwise a sub-fetch is started by the
/// transducer navigations use, in the renderer's table, on connections of its
/// tab whose partition key is its domain. The two differ only in the frames
/// that answer them.
pub open spec fn fetch_sub(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, script: bool, request: u64, url: Seq<u8>) -> (State, Seq<Output>) {
    let (serial, in_document) = subcount_of(s.subcounts, r.id, r.lock);
    let refused = (s, reply_failed(r, script, request));
    if live_subfetches(s.subfetches, r.id, r.lock) >= max_subfetches_at_once() || in_document >= max_subfetches_per_document() || serial
        >= max_subfetch_serial() {
        refused
    } else {
        match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
            None => refused,
            Some(relative) => match (urls.resolve)(r.url, relative) {
                None => refused,
                Some(resolved) => match (fetch.parse)(resolved) {
                    None => refused,
                    Some(parsed) => {
                        let (fs, actions) = clazel_fetch::transducer::spec::start(parsed);
                        let f = SubFetch {
                            renderer: r.id,
                            lock: r.lock,
                            serial,
                            request,
                            script,
                            tab: r.tab,
                            fetch: fs,
                            hop: 0,
                            started: s.now,
                            partition: crate::domain::domain_of_renderer(rules, r),
                            ended: false,
                            api: None,
                        };
                        let (hop, out, end) = sub_actions(r.id, serial, request, script, 0, actions);
                        let counts = set_subcount(s.subcounts, r.id, r.lock, serial + 1, in_document + 1);
                        let table = match end {
                            None => s.subfetches.push(SubFetch { hop, ..f }),
                            Some(_) => s.subfetches,
                        };
                        let outs = match end {
                            None => out,
                            Some(frames) => out + seq![Output::ToRenderer { id: r.id, bytes: frames }],
                        };
                        (State { subfetches: table, subcounts: counts, ..s }, outs)
                    },
                },
            },
        }
    }
}

/// A single `ToRenderer` of the failure frame of a sub-fetch of kind
/// `script`, to renderer `r`.
pub open spec fn reply_failed(r: Renderer, script: bool, request: u64) -> Seq<Output> {
    seq![Output::ToRenderer { id: r.id, bytes: sub_failed_frame(script, request) }]
}

/// `FetchStyle` (item 5.19): [`fetch_sub`] for a style sheet.
pub open spec fn fetch_style(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, request: u64, url: Seq<u8>) -> (State, Seq<Output>) {
    fetch_sub(rules, urls, fetch, s, r, false, request, url)
}

/// `FetchScript` (item 7.16): [`fetch_sub`] for a script.
pub open spec fn fetch_script(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, request: u64, url: Seq<u8>) -> (State, Seq<Output>) {
    fetch_sub(rules, urls, fetch, s, r, true, request, url)
}

/// `UpdateUrl { replace, url }` (item 7.16) of the committed renderer `r`:
/// the kernel's part of HTML §7.2.5's "shared history push/replace state
/// steps"
/// (<https://html.spec.whatwg.org/multipage/nav-history-apis.html#shared-history-push/replace-state-steps>),
/// which the renderer runs first:
///
/// - step 4, "Let newURL be document's URL", and step 5, "If url is not
///   null or the empty string": an empty `url` changes nothing;
/// - step 5.1, "Set newURL to the result of encoding-parsing a URL given
///   url, relative to the relevant settings object": the text decoded as
///   UTF-8 and resolved against the committed URL, as `Navigate`'s is;
/// - steps 5.2 and 5.3, "If newURL is failure" or "If document cannot have
///   its URL rewritten to newURL, then throw a "SecurityError"": a URL that
///   does not decode or resolve, or whose origin is not the renderer's lock,
///   or a renderer whose lock is opaque, changes nothing (the renderer has
///   already thrown; see the modelling choices);
/// - step 10, "Run the URL and history update steps given document and
///   newURL": the document's URL becomes newURL ([`set_doc_url`]), which is
///   what the address bar shows from then on.
///
/// `replace` is not read: the kernel keeps no session history. There is no
/// reply.
pub open spec fn update_url(urls: UrlFns, s: State, r: Renderer, url: Seq<u8>) -> (State, Seq<Output>) {
    if url.len() == 0 {
        (s, seq![])
    } else {
        match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
            None => (s, seq![]),
            Some(relative) => match (urls.resolve)(r.url, relative) {
                None => (s, seq![]),
                Some(resolved) => if r.lock is Tuple && lock_of_url(urls, resolved, r.id) == Some(r.lock) {
                    (State { doc_urls: set_doc_url(s.doc_urls, r.id, r.lock, resolved), ..s }, seq![])
                } else {
                    (s, seq![])
                },
            },
        }
    }
}

/// `OpenTab { url }` (item 7.16) of the committed renderer `r`: HTML's
/// "window open steps" (§7.2.2.1,
/// <https://html.spec.whatwg.org/multipage/nav-history-apis.html#window-open-steps>)
/// as the kernel decides them:
///
/// - step 5, "If the user agent has been configured to block popups ... or
///   `sourceDocument` does not have transient activation": a renderer with
///   no live activation ([`activation_left`] 0, which the kernel recorded
///   from a real input) opens nothing and changes nothing;
/// - "consume user activation" (HTML §6.4.3): the activation is spent
///   ([`forget_activation`]) whether or not the URL then opens a tab;
/// - step 6.4, "parse the URL" relative to the sender's document: the text
///   decoded as UTF-8 and resolved against the committed URL, as `Navigate`'s
///   is; a URL that does not decode or resolve changes nothing;
/// - the new tab is the host's own `OpenTab` without a script ([`open_tab`]):
///   a URL with no lock (including scheme `javascript`) opens none.
///
/// There is no reply.
pub open spec fn open_tab_from(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, url: Seq<u8>) -> (State, Seq<Output>) {
    if activation_left(s.acts, r) == 0 {
        (s, seq![])
    } else {
        match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
            None => (s, seq![]),
            Some(relative) => match (urls.resolve)(r.url, relative) {
                None => (s, seq![]),
                Some(resolved) => popup_result(rules, urls, fetch, s, r, resolved),
            },
        }
    }
}

/// The popup of the committed renderer `r` to the resolved URL `resolved`:
/// the host's `OpenTab` of it without a script ([`open_tab`]), then the
/// activation spent ([`forget_activation`]; `open_tab` leaves it alone).
pub open spec fn popup_result(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, r: Renderer, resolved: Seq<u32>) -> (State, Seq<Output>) {
    let (s1, out) = open_tab(rules, urls, fetch, s, resolved, None);
    (State { acts: forget_activation(s1.acts, r.id, r.lock), ..s1 }, out)
}

// ---------------------------------------------------------------------
// `fetch()` and XHR (phase-7.md item 7.16).
// ---------------------------------------------------------------------

/// Mode "same-origin".
pub open spec fn mode_same_origin() -> u64 {
    0
}

/// Mode "cors".
pub open spec fn mode_cors() -> u64 {
    1
}

/// Mode "no-cors".
pub open spec fn mode_no_cors() -> u64 {
    2
}

/// The page's header texts `ts` (name, value, name, value, ...) as field
/// lines, in order; `None` if their number is odd.
pub open spec fn header_pairs(ts: Seq<Seq<u8>>) -> Option<Seq<clazel_http::field::spec::FieldLine>>
    decreases ts.len(),
{
    if ts.len() == 0 {
        Some(seq![])
    } else if ts.len() == 1 {
        None
    } else {
        match header_pairs(ts.subrange(2, ts.len() as int)) {
            Some(rest) => Some(seq![clazel_http::field::spec::FieldLine { name: ts[0], value: ts[1] }] + rest),
            None => None,
        }
    }
}

/// Fetch §2.2.2: "A CORS-unsafe request-header byte is a byte byte for
/// which one of the following is true: byte is less than 0x20 and is not
/// 0x09 HT; byte is 0x22 ("), 0x28 (left parenthesis), 0x29 (right
/// parenthesis), 0x3A (:), 0x3C (<), 0x3E (>), 0x3F (?), 0x40 (@), 0x5B
/// ([), 0x5C (\), 0x5D (]), 0x7B ({), 0x7D (}), or 0x7F DEL."
pub open spec fn cors_unsafe_byte(b: u8) -> bool {
    (b < 0x20 && b != 0x09) || b == 0x22 || b == 0x28 || b == 0x29 || b == 0x3A || b == 0x3C || b == 0x3E || b == 0x3F || b == 0x40 || b == 0x5B
        || b == 0x5C || b == 0x5D || b == 0x7B || b == 0x7D || b == 0x7F
}

/// `application/x-www-form-urlencoded`, `multipart/form-data` and
/// `text/plain`: the essences a CORS-safelisted `Content-Type` may have.
pub open spec fn safelisted_essences() -> Seq<Seq<u8>> {
    seq![
        seq![0x61u8, 0x70, 0x70, 0x6C, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x2F, 0x78, 0x2D, 0x77, 0x77, 0x77, 0x2D, 0x66, 0x6F, 0x72, 0x6D, 0x2D, 0x75, 0x72, 0x6C, 0x65, 0x6E, 0x63, 0x6F, 0x64, 0x65, 0x64],
        seq![0x6Du8, 0x75, 0x6C, 0x74, 0x69, 0x70, 0x61, 0x72, 0x74, 0x2F, 0x66, 0x6F, 0x72, 0x6D, 0x2D, 0x64, 0x61, 0x74, 0x61],
        seq![0x74u8, 0x65, 0x78, 0x74, 0x2F, 0x70, 0x6C, 0x61, 0x69, 0x6E],
    ]
}

/// `v`, byte-lowercased, is `e` or starts with `e;`.
pub open spec fn has_essence(v: Seq<u8>, e: Seq<u8>) -> bool {
    let l = clazel_fetch::request::spec::byte_lowercase(v);
    l == e || clazel_fetch::request::spec::starts_with(l, e + seq![0x3Bu8])
}

/// A body `Content-Type` that needs no CORS preflight (Fetch §2.2.2
/// "CORS-safelisted request-header", the `content-type` case: at most 128
/// octets, no CORS-unsafe request-header byte, and a MIME type whose essence
/// is one of [`safelisted_essences`]), or the empty value of a body with no
/// type. The MIME type is not parsed: the value must be the essence itself,
/// in any case, or start with it and `;` (a subset of what parsing accepts;
/// listed).
pub open spec fn content_type_safelisted(v: Seq<u8>) -> bool {
    v.len() == 0 || (v.len() <= 128 && (forall|i: int| 0 <= i < v.len() ==> !cors_unsafe_byte(#[trigger] v[i])) && (exists|k: int|
        0 <= k < safelisted_essences().len() && has_essence(v, #[trigger] safelisted_essences()[k])))
}

/// The request a `Fetch` of renderer `r` makes, before its URL is known to
/// be same-origin or not: `GET` with no body, or `POST` with a body of at
/// most [`clazel_fetch::request::spec::max_request_body`] octets; the page's
/// headers in pairs, those Fetch forbids and those the client sets itself
/// dropped ([`clazel_fetch::request::spec::filter_author_headers`]); the
/// renderer's lock as the request's origin; `cors` set in mode "cors".
/// `None` for any other method, an odd number of header texts or a mode
/// above 2.
pub open spec fn api_request(r: Renderer, method: Seq<u8>, content_type: Seq<u8>, body: Seq<u8>, mode: u64, headers: Seq<Seq<u8>>) -> Option<
    clazel_fetch::request::spec::Req,
> {
    match (submit_request(r, method, content_type, body), header_pairs(headers)) {
        (Some(req), Some(lines)) => if mode > mode_no_cors() {
            None
        } else {
            Some(
                clazel_fetch::request::spec::Req {
                    headers: clazel_fetch::request::spec::filter_author_headers(lines),
                    cors: mode == mode_cors(),
                    ..req
                },
            )
        },
        _ => None,
    }
}

/// A request that leaves the document's origin from its first URL needs no
/// CORS preflight, which this kernel does not send: no header of the page's
/// and a safelisted body type (`GET` and `POST` are CORS-safelisted
/// methods). Fetch §4.1 main fetch step 12 would preflight anything else in
/// mode "cors", and the `request-no-cors` guard refuses it in mode
/// "no-cors"; here it is refused in both.
pub open spec fn needs_no_preflight(req: clazel_fetch::request::spec::Req) -> bool {
    req.headers.len() == 0 && match req.body {
        Some(p) => content_type_safelisted(p.content_type),
        None => true,
    }
}

/// "Access-Control-Allow-Origin", byte-lowercased (field names compare
/// case-insensitively, RFC 9110 §5.1).
pub open spec fn lit_acao() -> Seq<u8> {
    seq![
        0x61u8, 0x63, 0x63, 0x65, 0x73, 0x73, 0x2D, 0x63, 0x6F, 0x6E, 0x74, 0x72, 0x6F, 0x6C, 0x2D, 0x61, 0x6C, 0x6C, 0x6F, 0x77, 0x2D, 0x6F, 0x72, 0x69, 0x67,
        0x69, 0x6E,
    ]
}

/// "*".
pub open spec fn lit_star() -> Seq<u8> {
    seq![0x2Au8]
}

/// "null".
pub open spec fn lit_null_origin() -> Seq<u8> {
    seq![0x6Eu8, 0x75, 0x6C, 0x6C]
}

/// Fetch "byte-serializing a request origin" for a request whose origin is
/// `lock`: step 2, "If request's redirect-taint is not "same-origin", then
/// return "null""; step 3, the origin serialized (an opaque one is
/// "null"), as octets.
pub open spec fn request_origin(lock: clazel_origin::spec::Origin, tainted: bool) -> Seq<u8> {
    if tainted {
        lit_null_origin()
    } else {
        clazel_origin::spec::serialization_of_origin(lock).map_values(|c: u32| c as u8)
    }
}

/// Fetch §4.10 "CORS check", with credentials mode "same-origin" (the only
/// one this kernel uses): "1. Let origin be the result of getting
/// `Access-Control-Allow-Origin` from response's header list. 2. If origin
/// is null, then return failure. 3. If request's credentials mode is not
/// "include" and origin is `*`, then return success. 4. If the result of
/// byte-serializing a request origin with request is not origin, then
/// return failure. 5. If request's credentials mode is not "include", then
/// return success." "Getting" is the combined field value (RFC 9110 §5.2).
pub open spec fn cors_check(response: clazel_http::message::spec::Response, origin: Seq<u8>) -> bool {
    match clazel_http::field::spec::combined_field_value(response.fields, lit_acao()) {
        // 2.
        None => false,
        // 3., 4. and 5.
        Some(v) => v == lit_star() || v == origin,
    }
}

/// The renderer may read the response a `Fetch` in mode `mode` ended with at
/// `url`: a basic response (the final URL's origin is the lock and no
/// redirect left the origin: Fetch's response tainting "basic"), or, in
/// mode "cors", one that passed [`cors_check`].
pub open spec fn api_readable(
    fetch: FetchFns,
    lock: clazel_origin::spec::Origin,
    mode: u64,
    tainted: bool,
    url: clazel_url::url::spec::Url,
    response: clazel_http::message::spec::Response,
) -> bool {
    ((fetch.urls.origin)(url) == lock && !tainted) || (mode == mode_cors() && cors_check(response, request_origin(lock, tainted)))
}

/// The `FetchBody` frames of `body`, in order: consecutive pieces of at most
/// `max_fetch_chunk` octets, none for an empty body.
pub open spec fn fetch_body_frames(request: u64, body: Seq<u8>) -> Seq<u8>
    decreases body.len(),
{
    if body.len() == 0 {
        seq![]
    } else if body.len() <= clazel_ipc::message::spec::max_fetch_chunk() {
        reply_frame(clazel_ipc::message::spec::Message::FetchBody { request, bytes: body })
    } else {
        reply_frame(clazel_ipc::message::spec::Message::FetchBody { request, bytes: body.take(clazel_ipc::message::spec::max_fetch_chunk() as int) })
            + fetch_body_frames(request, body.skip(clazel_ipc::message::spec::max_fetch_chunk() as int))
    }
}

/// The frames of a response the renderer may read: `FetchResponse` with
/// its status and combined `Content-Type`, the `FetchBody` frames and
/// `FetchEnd`, as one write.
pub open spec fn fetch_frames(request: u64, response: clazel_http::message::spec::Response) -> Seq<u8> {
    reply_frame(
        clazel_ipc::message::spec::Message::FetchResponse {
            request,
            status: response.status_line.status as u64,
            content_type: response_document(response).content_type,
        },
    ) + fetch_body_frames(request, response.body) + reply_frame(clazel_ipc::message::spec::Message::FetchEnd { request })
}

/// The frames of an opaque filtered response (Fetch §2.2.6: "status is
/// 0, status message is the empty byte sequence, header list is empty, body
/// is null"): `FetchResponse` with status 0 and no content type, then
/// `FetchEnd`.
pub open spec fn fetch_opaque_frames(request: u64) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::FetchResponse { request, status: 0, content_type: seq![] }) + reply_frame(
        clazel_ipc::message::spec::Message::FetchEnd { request },
    )
}

/// The frame of `FetchFailed`.
pub open spec fn fetch_failed_frame(request: u64) -> Seq<u8> {
    reply_frame(clazel_ipc::message::spec::Message::FetchFailed { request })
}

/// The first action of `actions` that ends a fetch (`Done` or `Fail`).
pub open spec fn end_action(actions: Seq<NetAction>) -> Option<NetAction>
    decreases actions.len(),
{
    if actions.len() == 0 {
        None
    } else if actions[0] is Done || actions[0] is Fail {
        Some(actions[0])
    } else {
        end_action(actions.drop_first())
    }
}

/// The response a request with origin `lock` ended with at `url`, with
/// redirect-taint `tainted`, is basic (Fetch §4.1 main fetch step 12: the
/// current URL's origin is the request's origin and the response tainting
/// is still "basic", which a redirect that left the origin ends). Any other
/// response to a "no-cors" request has response tainting "opaque".
pub open spec fn basic_response(fetch: FetchFns, lock: clazel_origin::spec::Origin, tainted: bool, url: clazel_url::url::spec::Url) -> bool {
    !tainted && (fetch.urls.origin)(url) == lock
}

/// The answer to a `Fetch` whose transducer ended with `actions`, with
/// redirect-taint `tainted` (Fetch §4.1 main fetch steps 12 and 14, and
/// §4.4 HTTP fetch step 4.4's CORS check): a readable response
/// ([`api_readable`]) is [`fetch_frames`]; otherwise mode "same-origin"
/// and mode "cors" give a network error (`FetchFailed`) and mode "no-cors"
/// an opaque filtered response ([`fetch_opaque_frames`]) if ORB allows the
/// response ([`crate::orb::orb_allows`]; the pull request's HTTP fetch step 4.4) and a
/// network error if not. A `Fail` is a network error.
pub open spec fn api_end(fetch: FetchFns, lock: clazel_origin::spec::Origin, request: u64, mode: u64, tainted: bool, actions: Seq<NetAction>) -> Seq<u8> {
    match end_action(actions) {
        Some(clazel_fetch::transducer::spec::Action::Done { url, response }) => if api_readable(fetch, lock, mode, tainted, url, response) {
            fetch_frames(request, response)
        } else if mode == mode_no_cors() && crate::orb::orb_allows(response) {
            fetch_opaque_frames(request)
        } else {
            fetch_failed_frame(request)
        },
        _ => fetch_failed_frame(request),
    }
}

/// ORB on the end of a style sheet or script fetch (both mode "no-cors"):
/// `end`, the frames [`sub_actions`] gave, unless the fetch ended with a
/// response that is not basic ([`basic_response`]: response tainting
/// "opaque") and that ORB does not allow ([`crate::orb::orb_allows`]), which is a
/// network error: `StyleFailed` or `ScriptFailed`. Opaque, so the step's
/// unfolding stays small; the proofs that read it reveal it.
#[verifier::opaque]
pub open spec fn orb_end(fetch: FetchFns, f: SubFetch, fs: FetchState, actions: Seq<NetAction>, end: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match (end, end_action(actions)) {
        (Some(_), Some(clazel_fetch::transducer::spec::Action::Done { url, response })) => if !basic_response(fetch, f.lock, fs.req.origin_tainted, url)
            && !crate::orb::orb_allows(response) {
            Some(sub_failed_frame(f.script, f.request))
        } else {
            end
        },
        _ => end,
    }
}

/// The frames a sub-fetch ends with: for a style sheet or script fetch,
/// [`orb_end`] of `end`, the `Style*` or `Script*` frames [`sub_actions`]
/// gave; for a `Fetch`, [`api_end`] in their place. The transducer's state
/// after the step is `fs`.
pub open spec fn api_finish(fetch: FetchFns, f: SubFetch, fs: FetchState, actions: Seq<NetAction>, end: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match (f.api, end) {
        (Some(mode), Some(_)) => Some(api_end(fetch, f.lock, f.request, mode, fs.req.origin_tainted, actions)),
        (None, Some(_)) => orb_end(fetch, f, fs, actions, end),
        _ => end,
    }
}

/// The frame a sub-fetch fails with: `FetchFailed` for a `Fetch`, else
/// [`sub_failed_frame`].
pub open spec fn failed_frame_of(f: SubFetch) -> Seq<u8> {
    if f.api is Some {
        fetch_failed_frame(f.request)
    } else {
        sub_failed_frame(f.script, f.request)
    }
}

/// A committed renderer's `Fetch { request, method, url, content_type,
/// body, mode, headers }` (item 7.16): refused with `FetchFailed` past the
/// sub-fetch limits (it counts as a sub-fetch), for a request
/// [`api_request`] does not build, for a URL that does not decode, resolve
/// or parse, in mode "same-origin" for a URL of another origin (Fetch §4.1
/// main fetch step 12, "request's mode is "same-origin"": a network error),
/// and for a URL of another origin when the request would need a CORS
/// preflight ([`needs_no_preflight`]). Otherwise a sub-fetch is started
/// with the request ([`clazel_fetch::transducer::spec::start_req`]), with
/// `api` set to the mode, by the transducer navigations use; its jar is
/// the sub-fetches' (cookies on same-origin hops only: credentials mode
/// "same-origin").
pub open spec fn fetch_api(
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
    mode: u64,
    headers: Seq<Seq<u8>>,
) -> (State, Seq<Output>) {
    let (serial, in_document) = subcount_of(s.subcounts, r.id, r.lock);
    let refused = (s, seq![Output::ToRenderer { id: r.id, bytes: fetch_failed_frame(request) }]);
    if live_subfetches(s.subfetches, r.id, r.lock) >= max_subfetches_at_once() || in_document >= max_subfetches_per_document() || serial
        >= max_subfetch_serial() {
        refused
    } else {
        match api_request(r, method, content_type, body, mode, headers) {
            None => refused,
            Some(req) => match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
                None => refused,
                Some(relative) => match (urls.resolve)(r.url, relative) {
                    None => refused,
                    Some(resolved) => match (fetch.parse)(resolved) {
                        None => refused,
                        Some(parsed) => if (fetch.urls.origin)(parsed) != r.lock && (mode == mode_same_origin() || !needs_no_preflight(req)) {
                            refused
                        } else {
                            let (fs, actions) = clazel_fetch::transducer::spec::start_req(parsed, req);
                            let f = SubFetch {
                                renderer: r.id,
                                lock: r.lock,
                                serial,
                                request,
                                script: false,
                                tab: r.tab,
                                fetch: fs,
                                hop: 0,
                                started: s.now,
                                partition: crate::domain::domain_of_renderer(rules, r),
                                ended: false,
                                api: Some(mode),
                            };
                            let (hop, out, end) = sub_actions(r.id, serial, request, false, 0, actions);
                            let end = api_finish(fetch, f, fs, actions, end);
                            let counts = set_subcount(s.subcounts, r.id, r.lock, serial + 1, in_document + 1);
                            let table = match end {
                                None => s.subfetches.push(SubFetch { hop, ..f }),
                                Some(_) => s.subfetches,
                            };
                            let outs = match end {
                                None => out,
                                Some(frames) => out + seq![Output::ToRenderer { id: r.id, bytes: frames }],
                            };
                            (State { subfetches: table, subcounts: counts, ..s }, outs)
                        },
                    },
                },
            },
        }
    }
}

/// The message asks for a sub-fetch: a `FetchStyle` or a `FetchScript`.
pub open spec fn is_sub_request(m: clazel_ipc::message::spec::Message) -> bool {
    m is FetchStyle || m is FetchScript
}

/// The `request` id of a sub-fetch request (0 for any other message).
pub open spec fn sub_request_id(m: clazel_ipc::message::spec::Message) -> u64 {
    match m {
        clazel_ipc::message::spec::Message::FetchStyle { request, .. } => request,
        clazel_ipc::message::spec::Message::FetchScript { request, .. } => request,
        _ => 0,
    }
}

/// The `url` of a sub-fetch request (empty for any other message).
pub open spec fn sub_request_url(m: clazel_ipc::message::spec::Message) -> Seq<u8> {
    match m {
        clazel_ipc::message::spec::Message::FetchStyle { url, .. } => url,
        clazel_ipc::message::spec::Message::FetchScript { url, .. } => url,
        _ => seq![],
    }
}

/// Sub-fetch `f`'s renderer is live, committed and locked to its lock, and
/// `f` has not ended: `f` belongs to the renderer's current document.
pub open spec fn subfetch_live(s: State, f: SubFetch) -> bool {
    !f.ended && match find_by_id(s.renderers, f.renderer, 0) {
        Some(i) => s.renderers[i].lock == f.lock && s.renderers[i].committed,
        None => false,
    }
}

/// `SubNet { renderer, serial, hop, input }` (item 5.19): the network shell
/// reports on connection `hop` of a sub-fetch. Anything but the current
/// connection of a live sub-fetch is ignored in full. Otherwise the
/// transducer steps with the kernel's jar if the current request carries
/// credentials and with no jar if not; its jar operations are applied only
/// in the first case.
pub open spec fn sub_net(rules: Seq<clazel_psl::spec::Rule>, fetch: FetchFns, s: State, renderer: nat, serial: nat, hop: nat, input: NetInput) -> (State, Seq<Output>) {
    match subnet_target(s, renderer, serial) {
        None => (s, seq![]),
        Some(f) => if !subfetch_live(s, f) || hop == 0 || f.hop != hop {
            (s, seq![])
        } else {
            let cred = credentialed(fetch, f.lock, f.fetch.url);
            let (fs, actions, ops) = clazel_fetch::transducer::spec::step(fetch.http, fetch.urls, f.fetch, input, subfetch_jar(fetch, s, f), s.now);
            let jar = if cred { apply_net_ops(rules, s.jar, ops) } else { s.jar };
            let (h, out, end) = sub_actions(renderer, serial, f.request, f.script, hop, actions);
            // Item 7.16: a `Fetch` ends with its own frames.
            let end = api_finish(fetch, f, fs, actions, end);
            let (table, outs) = sub_finish(s.subfetches, SubFetch { fetch: fs, hop: h, ..f }, out, end);
            (State { subfetches: table, jar, ..s }, outs)
        },
    }
}

/// The sub-fetch a `SubNet` of renderer `renderer` and serial `serial` is
/// about: the renderer's (by its current lock), if the renderer is live.
pub open spec fn subnet_target(s: State, renderer: nat, serial: nat) -> Option<SubFetch> {
    match find_by_id(s.renderers, renderer, 0) {
        None => None,
        Some(i) => subfetch_of(s.subfetches, renderer, s.renderers[i].lock, serial),
    }
}

/// What a `Tick` does to the sub-fetches (item 5.19): one that is no longer
/// live has its connection closed and is dropped; one that started
/// [`subfetch_timeout`] seconds ago or more fails (its connection closed,
/// `StyleFailed` to its renderer) and is dropped; the others stay.
pub open spec fn sweep(s: State, fs: Seq<SubFetch>) -> (Seq<SubFetch>, Seq<Output>)
    decreases fs.len(),
{
    if fs.len() == 0 {
        (seq![], seq![])
    } else {
        let f = fs[0];
        let (rest, out) = sweep(s, fs.drop_first());
        let close = if f.hop > 0 { seq![Output::SubClose { renderer: f.renderer, serial: f.serial, hop: f.hop }] } else { seq![] };
        if !subfetch_live(s, f) {
            (rest, close + out)
        } else if s.now >= f.started + subfetch_timeout() {
            (rest, close + seq![Output::ToRenderer { id: f.renderer, bytes: failed_frame_of(f) }] + out)
        } else {
            (seq![f] + rest, out)
        }
    }
}

/// `Tick(time)`: [`tick`], then [`sweep`] at the new time.
pub open spec fn tick_all(s: State, time: int) -> (State, Seq<Output>) {
    let s1 = tick(s, time).0;
    let (table, out) = sweep(s1, s1.subfetches);
    (State { subfetches: table, ..s1 }, out)
}

/// The message in a frame a renderer sent: it must decode, and be one a
/// renderer may send.
pub open spec fn decode_renderer_frame(bytes: Seq<u8>) -> Option<clazel_ipc::message::spec::Message> {
    match clazel_ipc::message::spec::decode_framed(bytes) {
        Some(m) => if clazel_ipc::message::spec::is_from_renderer(m) { Some(m) } else { None },
        None => None,
    }
}

/// The message in a frame renderer `r` sent, if `r` may send it: a message
/// a renderer may send, and `Display` or `Title` (item 5.18) only once `r`
/// is committed.
pub open spec fn accepted_message(r: Renderer, bytes: Seq<u8>) -> Option<clazel_ipc::message::spec::Message> {
    match decode_renderer_frame(bytes) {
        Some(m) => if (m is Display || m is Title || m is FetchStyle || m is FetchScript || m is Submit || m is UpdateUrl || m is OpenTab || m is Fetch) && !r.committed {
            None
        } else {
            Some(m)
        },
        None => None,
    }
}

/// A message that decoded, from the renderer `r`.
pub open spec fn handle_message(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    r: Renderer,
    m: clazel_ipc::message::spec::Message,
) -> (State, Seq<Output>) {
    match m {
        // The getter: "if the document is a cookie-averse Document object,
        // then the user agent must return the empty string. [...]
        // Otherwise, the user agent must return the cookie-string for the
        // document's URL for a "non-HTTP" API".
        clazel_ipc::message::spec::Message::CookieGet => if cookie_averse(rules, r.lock) {
            (s, reply(r, clazel_ipc::message::spec::Message::CookieValue { cookie_string: seq![] }))
        } else {
            let url = request_url_of(urls, r);
            let ctx = document_context(r.lock);
            (
                State { jar: clazel_cookie::storage::spec::jar_after_retrieval(rules, s.jar, url, ctx, s.now), ..s },
                reply(r, clazel_ipc::message::spec::Message::CookieValue { cookie_string: clazel_cookie::storage::spec::retrieve_cookie_string(rules, s.jar, url, ctx, s.now) }),
            )
        },
        // The setter: "if the document is a cookie-averse Document object,
        // then the user agent must do nothing. [...] Otherwise, the user
        // agent must act as it would when receiving a set-cookie-string for
        // the document's URL via a "non-HTTP" API".
        clazel_ipc::message::spec::Message::CookieSet { cookie_string } => if cookie_averse(rules, r.lock) {
            (s, seq![])
        } else {
            let url = request_url_of(urls, r);
            let ctx = document_context(r.lock);
            (State { jar: clazel_cookie::storage::spec::store_a_set_cookie_string(rules, s.jar, cookie_string, url, ctx, s.now), ..s }, seq![])
        },
        // `localStorage`: "Throws a SecurityError DOMException if the
        // Document's origin is an opaque origin".
        clazel_ipc::message::spec::Message::StorageGetItem { .. }
        | clazel_ipc::message::spec::Message::StorageSetItem { .. }
        | clazel_ipc::message::spec::Message::StorageRemoveItem { .. }
        | clazel_ipc::message::spec::Message::StorageClear
        | clazel_ipc::message::spec::Message::StorageKey { .. }
        | clazel_ipc::message::spec::Message::StorageLength => if r.lock is Opaque {
            (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_security() }))
        } else {
            storage_call(s, r, m)
        },
        // `Navigate { url }`: resolve against the committed URL, then
        // exactly `NavigateTab(its tab, resolved)`.
        clazel_ipc::message::spec::Message::Navigate { url } => match clazel_encoding::utf8::spec::utf8_decode_without_bom_or_fail(url) {
            None => (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_bad_url() })),
            Some(relative) => match (urls.resolve)(r.url, relative) {
                None => (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_bad_url() })),
                Some(resolved) => if lock_of_url(urls, resolved, s.next_id) is None {
                    (s, reply(r, clazel_ipc::message::spec::Message::Error { code: error_unlocked(urls, resolved) }))
                } else {
                    begin_navigation(rules, urls, fetch, s, r.tab, resolved, clazel_fetch::request::spec::get_req())
                },
            },
        },
        // Item 6.16.
        clazel_ipc::message::spec::Message::Submit { url, method, content_type, body } => submit(rules, urls, fetch, s, r, url, method, content_type, body),
        // `Display` (phase-4.md item 4.12): shown for the sender's tab, under
        // its committed URL; neither comes from the message.
        // Item 7.16: the URL is the document's, which an accepted
        // `UpdateUrl` may have set ([`doc_url_of`]).
        clazel_ipc::message::spec::Message::Display { title, text, links } => (s, seq![Output::Show { tab: r.tab, url: doc_url_of(s.doc_urls, r), title, text, links }]),
        // Item 5.18: the renderer's title, kept for its `Paint`s.
        clazel_ipc::message::spec::Message::Title { title } => (State { titles: set_title(s.titles, r.id, r.lock, title), ..s }, seq![]),
        // Item 5.19.
        clazel_ipc::message::spec::Message::FetchStyle { request, url } => fetch_style(rules, urls, fetch, s, r, request, url),
        // Item 7.16.
        clazel_ipc::message::spec::Message::FetchScript { request, url } => fetch_script(rules, urls, fetch, s, r, request, url),
        // Item 7.16: `pushState` and `replaceState`.
        clazel_ipc::message::spec::Message::UpdateUrl { replace, url } => update_url(urls, s, r, url),
        // Item 7.16: `window.open`, only with the kernel's own record of a
        // user input.
        clazel_ipc::message::spec::Message::OpenTab { url } => open_tab_from(rules, urls, fetch, s, r, url),
        // Item 7.16: `fetch()` and XHR.
        clazel_ipc::message::spec::Message::Fetch { request, method, url, content_type, body, mode, headers } => fetch_api(
            rules,
            urls,
            fetch,
            s,
            r,
            request,
            method,
            url,
            content_type,
            body,
            mode,
            headers,
        ),
        // A message a renderer may not send: unreachable, see
        // `decode_renderer_frame`.
        _ => (s, seq![]),
    }
}

/// `FromRenderer(id, bytes)`.
pub open spec fn from_renderer(
    rules: Seq<clazel_psl::spec::Rule>,
    urls: UrlFns,
    fetch: FetchFns,
    s: State,
    id: nat,
    bytes: Seq<u8>,
) -> (State, Seq<Output>) {
    match find_by_id(s.renderers, id, 0) {
        // An id that names no renderer: ignored.
        None => (s, seq![]),
        Some(i) => match accepted_message(s.renderers[i], bytes) {
            // A frame that is not a message this renderer may send: the
            // sender is killed.
            None => kill_renderer(s, i, id),
            Some(m) => handle_message(rules, urls, fetch, s, s.renderers[i], m),
        },
    }
}

/// The kernel's step function.
pub open spec fn step(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, e: Event) -> (State, Seq<Output>) {
    match e {
        Event::FromRenderer { id, bytes } => from_renderer(rules, urls, fetch, s, id, bytes),
        Event::OpenTab { url, script } => open_tab(rules, urls, fetch, s, url, script),
        Event::NavigateTab { tab, url } => begin_navigation(rules, urls, fetch, s, tab, url, clazel_fetch::request::spec::get_req()),
        Event::SubmitTab { tab, url, req } => begin_navigation(rules, urls, fetch, s, tab, url, req),
        Event::Net { conn, input } => net(rules, urls, fetch, s, conn, input),
        Event::RendererExited { id } => renderer_exited(s, id),
        Event::Tick { time } => tick_all(s, time),
        Event::SubNet { renderer, serial, hop, input } => sub_net(rules, fetch, s, renderer, serial, hop, input),
        Event::FromGpu { id, bytes } => from_gpu(s, id, bytes),
        Event::Resize { tab, width, height, scale } => resize(s, tab, Viewport { width, height, scale }),
        Event::Input { tab, input } => user_input(s, tab, input),
        Event::GpuExited { id } => gpu_exited(rules, s, id),
        Event::GpuSoftware => gpu_software(s),
        Event::GpuSiteExit { lock } => gpu_site_exit(s, crate::domain::domain_of_lock(rules, lock)),
        Event::RendererUnresponsive { id } => renderer_unresponsive(s, id),
    }
}

/// The state after running a trace of events from `s`.
pub open spec fn run_state(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, t: Seq<Event>) -> State
    decreases t.len(),
{
    if t.len() == 0 {
        s
    } else {
        run_state(rules, urls, fetch, step(rules, urls, fetch, s, t[0]).0, t.drop_first())
    }
}

/// The outputs of running a trace of events from `s`, in order.
pub open spec fn run_outputs(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State, t: Seq<Event>) -> Seq<Output>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else {
        let (s1, out) = step(rules, urls, fetch, s, t[0]);
        out + run_outputs(rules, urls, fetch, s1, t.drop_first())
    }
}

/// `s` is reachable: some trace from [`init_state`] leads to it.
pub open spec fn reachable(rules: Seq<clazel_psl::spec::Rule>, urls: UrlFns, fetch: FetchFns, s: State) -> bool {
    exists|t: Seq<Event>| run_state(rules, urls, fetch, init_state(), t) == s
}

} // verus!
