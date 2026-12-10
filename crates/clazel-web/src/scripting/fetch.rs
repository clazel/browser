//! `fetch()`, `Headers`, `Response` and `XMLHttpRequest` (phase-7.md item
//! 7.16's renderer half): Fetch §5† (the Fetch API) and the XMLHttpRequest
//! Standard, as natives installed on a bound page's global object
//! (`bound::install`), over the embedder's network.
//!
//! <https://fetch.spec.whatwg.org/#fetch-api> and
//! <https://xhr.spec.whatwg.org/> (section numbers carry the mark † of
//! phase-7.md: from memory, not read at a pinned commit; steps are quoted by
//! their words).
//!
//! **The network is the embedder's.** A `fetch()` or an XHR `send()` makes
//! an [`ApiRequest`] ([`super::Page::take_api_requests`]); the renderer sends
//! it as the kernel's `Fetch` message, and gives what the kernel answers
//! back to [`super::Page::api_event`] as [`ApiEvent`]s, in order: the
//! response's head (`FetchResponse`), its body's chunks (`FetchBody`), its
//! end (`FetchEnd`), or a network error (`FetchFailed`). The kernel does
//! Fetch's main fetch: it removes forbidden request headers, sets `Origin`
//! and `Referer`, runs the CORS check and ORB, and decides the credentials;
//! nothing here does any of that, and nothing here can widen it.
//!
//! **Each network event is a task** on the networking task source (HTML
//! §8.1.7†, Fetch's "queue a fetch task"): [`super::Page::api_event`] queues
//! one, and the embedder's next run of the event loop runs it. A task
//! settles the `fetch()` promise when the response's head arrives (Fetch
//! §5† `fetch()` step "processResponse": "resolve p with responseObject"),
//! and a body read (`text()`, `json()`, `arrayBuffer()`) when its end does;
//! an XHR moves through its states and fires its events as XHR's "process
//! response", "process body chunk" and "handle response end-of-body" say.
//!
//! Modelling choices (each listed):
//! - **What the kernel sends is all a response has**: a status, the
//!   `Content-Type` value, and the body. So a response's header list is that
//!   one header (or none), its status message is empty, its URL is the
//!   request's (a redirect is invisible: `redirected` is false), and its type
//!   is "basic" for the document's origin, "cors" for another, and "opaque"
//!   for a "no-cors" request to another (which the kernel answers with
//!   status 0 and no body).
//! - **Bodies are byte buffers**, not streams: `Response.body` is null and a
//!   body is read whole. `Blob`, `FormData`, `URLSearchParams` and
//!   `ReadableStream` bodies are not implemented; such an object, as any
//!   other, is converted to a string (the `USVString` arm of `BodyInit`).
//!   An `ArrayBuffer` is its bytes.
//! - **Only `GET` and `POST` reach the network**: the kernel refuses other
//!   methods (and, to another origin, any request that would need a CORS
//!   preflight, which it does not send) with a network error, which script
//!   sees as a `TypeError` (`fetch()`) or an `error` event (XHR).
//! - **Header values are text on the wire**: a request header value with an
//!   octet over 0x7F cannot be put in the kernel's message (its header
//!   fields are text strings), so the request is a network error.
//! - **`credentials`, `redirect`, `cache`, `referrer` and the other
//!   `RequestInit` members** are checked for their enumeration values and
//!   otherwise ignored: the kernel decides. An already aborted `signal`
//!   rejects with an `AbortError`; aborting a fetch in flight does nothing.
//!   There is no `Request` interface: `input` is a URL (an object is
//!   converted to a string).
//! - **XHR**: synchronous requests (`open(..., false)`) throw a
//!   `NetworkError` `DOMException` at `send()` (the renderer cannot block a
//!   script on the network); `timeout` is kept but not enforced; `upload`
//!   is an object whose listeners are never called; `responseXML` and the
//!   "document" and "blob" response types give null; events are ordinary
//!   objects with `ProgressEvent`'s members, not `ProgressEvent` instances,
//!   and `dispatchEvent` is not implemented. `progress` fires once per body
//!   chunk, not throttled to every 50 ms.
//! - **Iteration** (`Headers`' `entries`, `keys`, `values`, `forEach` and
//!   `@@iterator`) walks a snapshot of the sorted and combined list (an
//!   array's iterator), not the live list; a `HeadersInit` that is not an
//!   array or a `Headers` is read as a record (its own enumerable keys).
//! - **Limits** (phase-7.md 7.19): at most [`MAX_IN_FLIGHT`] requests in
//!   flight per page; past it a request is a network error at once. The
//!   kernel has its own, lower bound.

use std::collections::{HashMap, VecDeque};

use clazel_js::{
    Args, Callable, Error, ErrorKind, Handle, HostObject, Key, Local, PropertyDescriptor,
    Resolvers, Result, Scope, ValueKind,
};
use clazel_url::url::record::ParsedUrl;
use clazel_webidl::exception::DomErrorName;

use super::dom;
use super::element::report;
use super::state::{arena, state};
use crate::event_loop::{CallbackId, TaskSource};
use crate::page;

/// The most requests a page may have in flight (module docs, "Limits").
pub const MAX_IN_FLIGHT: usize = 1024;

/// Fetch's request mode, as the kernel's `Fetch` message carries it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApiMode {
    /// "same-origin" (the message's 0).
    SameOrigin,
    /// "cors" (1): `fetch()`'s default and XHR's.
    Cors,
    /// "no-cors" (2).
    NoCors,
}

impl ApiMode {
    /// The mode's number in the kernel's `Fetch` message.
    pub fn wire(self) -> u64 {
        match self {
            ApiMode::SameOrigin => 0,
            ApiMode::Cors => 1,
            ApiMode::NoCors => 2,
        }
    }
}

/// A request a script made, for the embedder to send.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiRequest {
    /// The page's id for the request, unique among all its fetches (script
    /// fetches included).
    pub id: u64,
    /// The method, normalized (`GET`, `POST`, ...).
    pub method: String,
    /// The URL, absolute, without its fragment.
    pub url: String,
    /// The author's request headers, name and value, in order (without
    /// `Content-Type`, which is [`ApiRequest::content_type`]).
    pub headers: Vec<(String, String)>,
    /// The body's `Content-Type`: the author's, or the one extracting the
    /// body gave; empty for no body.
    pub content_type: String,
    /// The body; empty for none.
    pub body: Vec<u8>,
    /// The mode.
    pub mode: ApiMode,
}

/// What the network says about an [`ApiRequest`], in the order it says it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ApiEvent {
    /// The response's head: its status (0 for an opaque response) and its
    /// `Content-Type` value (empty for none).
    Response {
        /// The status.
        status: u16,
        /// The `Content-Type` value.
        content_type: Vec<u8>,
    },
    /// The next chunk of the body.
    Body(Vec<u8>),
    /// The body has ended.
    End,
    /// A network error (before or after the head).
    Failed,
}

/// The objects the natives make their objects from, and the built-ins they
/// call, as the page's realm had them when they were installed (a script
/// that replaces `JSON.parse` does not change what `json()` does).
pub(crate) struct Shared {
    headers_proto: Handle,
    response_proto: Handle,
    xhr_proto: Handle,
    event_proto: Handle,
    upload_proto: Handle,
    json_parse: Handle,
    object_keys: Handle,
    array_values: Handle,
}

/// Who waits for a request.
enum Owner {
    /// A `fetch()` call.
    Fetch {
        /// The promise `fetch()` returned, until it is settled.
        promise: Option<Resolvers>,
        /// The `Response` objects whose body is this request's (the first,
        /// and its clones).
        responses: Vec<Handle>,
        /// Body reads waiting for the end of the body.
        waiters: Vec<(Resolvers, Consume)>,
        /// The request's mode.
        mode: ApiMode,
        /// The request's URL is not of the document's origin.
        cross_origin: bool,
    },
    /// An `XMLHttpRequest`.
    Xhr(Handle),
}

/// A request in flight.
pub(crate) struct InFlight {
    owner: Owner,
    /// The request's URL, serialized.
    url: String,
    /// The response's head has arrived.
    responded: bool,
    /// The body so far.
    body: Vec<u8>,
}

/// The page's Fetch API state.
#[derive(Default)]
pub(crate) struct ApiState {
    /// The realm's objects, once installed.
    pub(crate) shared: Option<Shared>,
    /// Requests the embedder has not taken yet.
    pub(crate) outgoing: Vec<ApiRequest>,
    /// Requests in flight, by id.
    pub(crate) in_flight: HashMap<u64, InFlight>,
    /// Network events whose tasks are queued, in order.
    pub(crate) events: VecDeque<(u64, ApiEvent)>,
}

// ---- Host object data ---------------------------------------------------------

/// The Headers object's guard (Fetch §5.2†).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Guard {
    /// "none".
    None,
    /// "immutable".
    Immutable,
}

/// A `Headers` object: its header list (names as given) and guard.
struct HeadersData {
    list: Vec<(String, String)>,
    guard: Guard,
}

impl HostObject for HeadersData {}

/// A body's bytes (Fetch §5.1† "body"; module docs: a buffer, not a stream).
#[derive(Debug, Clone)]
enum Body {
    /// Null.
    Null,
    /// All its bytes.
    Done(Vec<u8>),
    /// Still arriving for the request with this id.
    Pending(u64),
    /// The network failed while it arrived.
    Failed,
}

/// A `Response` object.
struct ResponseData {
    kind: &'static str,
    url: String,
    status: u16,
    status_text: String,
    headers: Handle,
    body: Body,
    used: bool,
}

impl HostObject for ResponseData {}

/// How a body read turns bytes into a value (Fetch §5.1† "consume body").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Consume {
    Text,
    Json,
    ArrayBuffer,
}

/// An event listener of an `XMLHttpRequest`: one added with
/// `addEventListener`, or its `on*` event handler (HTML §8.1.8.1†: the
/// handler is a listener, placed when it is first set).
#[derive(Clone)]
struct Listener {
    ty: String,
    callback: Handle,
    handler: bool,
    once: bool,
}

/// An `XMLHttpRequest` (XHR §3†: its associated concepts).
struct XhrData {
    /// "state": 0 unsent, 1 opened, 2 headers received, 3 loading, 4 done.
    state: u16,
    /// "send() flag".
    send: bool,
    /// "synchronous flag".
    sync: bool,
    method: String,
    url: String,
    /// "author request headers".
    headers: Vec<(String, String)>,
    /// The request in flight ("fetch controller").
    fetch: Option<u64>,
    /// "response" is a network error.
    error: bool,
    status: u16,
    content_type: Vec<u8>,
    /// "received bytes".
    received: Vec<u8>,
    /// "response type".
    response_type: String,
    /// "response object": `Some(None)` is failure.
    response_object: Option<Option<Handle>>,
    timeout: u32,
    with_credentials: bool,
    /// "override MIME type".
    override_mime: Option<String>,
    listeners: Vec<Listener>,
    upload: Option<Handle>,
}

impl HostObject for XhrData {}

impl XhrData {
    fn new() -> XhrData {
        XhrData {
            state: UNSENT,
            send: false,
            sync: false,
            method: String::new(),
            url: String::new(),
            headers: Vec::new(),
            fetch: None,
            error: true,
            status: 0,
            content_type: Vec::new(),
            received: Vec::new(),
            response_type: String::new(),
            response_object: None,
            timeout: 0,
            with_credentials: false,
            override_mime: None,
            listeners: Vec::new(),
            upload: None,
        }
    }
}

const UNSENT: u16 = 0;
const OPENED: u16 = 1;
const HEADERS_RECEIVED: u16 = 2;
const LOADING: u16 = 3;
const DONE: u16 = 4;

/// An `XMLHttpRequestUpload` (module docs: never fires).
struct UploadData;

impl HostObject for UploadData {}

// ---- Helpers --------------------------------------------------------------------

fn type_error(scope: &mut Scope<'_>, message: &str) -> Error {
    scope.throw_error(ErrorKind::TypeError, message)
}

fn dom_error(scope: &mut Scope<'_>, name: DomErrorName, message: &str) -> Error {
    page::dom_error(scope, name, message)
}

/// `f` over the data of `this`, a host object of type `T`; a `TypeError`
/// ("Illegal invocation", WebIDL §3.7.5†'s check of `this`) for anything
/// else.
fn with_data<T: HostObject, R>(
    scope: &mut Scope<'_>,
    this: Local<'_>,
    f: impl FnOnce(&mut T) -> R,
) -> Result<R> {
    match scope.host_data_mut::<T>(this) {
        Ok(d) => Ok(f(d)),
        Err(Error::WrongType(_)) => Err(type_error(scope, "Illegal invocation")),
        Err(e) => Err(e),
    }
}

fn shared<R>(scope: &mut Scope<'_>, f: impl FnOnce(&Shared) -> R) -> Result<R> {
    match &state(scope)?.api.shared {
        Some(s) => Ok(f(s)),
        None => Err(Error::WrongType("the Fetch API's objects")),
    }
}

fn is_nullish(scope: &Scope<'_>, v: Local<'_>) -> bool {
    matches!(scope.kind(v), ValueKind::Undefined | ValueKind::Null)
}

fn is_object(scope: &Scope<'_>, v: Local<'_>) -> bool {
    matches!(scope.kind(v), ValueKind::Object | ValueKind::Function)
}

/// WebIDL §3.2.10† `ByteString`: ToString, then a `TypeError` if a code
/// unit is over 0xFF; the string's octets, as the Latin-1 characters they
/// are.
fn byte_string(scope: &mut Scope<'_>, v: Local<'_>) -> Result<String> {
    let s = scope.to_string(v)?;
    let units = scope.string_to_utf16(s)?;
    let mut out = String::with_capacity(units.len());
    for u in units {
        match u8::try_from(u) {
            Ok(b) => out.push(char::from(b)),
            Err(_) => return Err(type_error(scope, "not a ByteString")),
        }
    }
    Ok(out)
}

/// WebIDL §3.2.11† `USVString`: ToString, lone surrogates replaced.
fn usv_string(scope: &mut Scope<'_>, v: Local<'_>) -> Result<String> {
    let s = scope.to_string(v)?;
    scope.string_to_string_lossy(s)
}

/// RFC 9110 §5.6.2 `token`: what a header name and a method must be.
fn is_token(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
}

/// Fetch §2.2† "normalize" a header value: "removing any leading and
/// trailing HTTP whitespace bytes" (HT, LF, CR, space).
fn normalize_value(v: &str) -> String {
    v.trim_matches(['\t', '\n', '\r', ' ']).to_owned()
}

/// Fetch §2.2† "header value": no leading or trailing HTTP tab or space
/// bytes (the value is normalized first), and no 0x00, 0x0A or 0x0D.
fn is_value(v: &str) -> bool {
    !v.contains(['\0', '\n', '\r'])
}

/// Byte-case-insensitive equality of two header names.
fn same_name(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

/// Fetch §2.2† "get" a header from a list: the values of every header named
/// `name`, combined with ", ", or `None`.
fn get_header(list: &[(String, String)], name: &str) -> Option<String> {
    let values: Vec<&str> = list
        .iter()
        .filter(|(n, _)| same_name(n, name))
        .map(|(_, v)| v.as_str())
        .collect();
    if values.is_empty() {
        None
    } else {
        Some(values.join(", "))
    }
}

/// Fetch §2.2† "combine": a header of that name gets ", " and the value;
/// else the header is appended.
fn combine_header(list: &mut Vec<(String, String)>, name: &str, value: &str) {
    match list.iter_mut().find(|(n, _)| same_name(n, name)) {
        Some((_, v)) => {
            v.push_str(", ");
            v.push_str(value);
        }
        None => list.push((name.to_owned(), value.to_owned())),
    }
}

/// Fetch §2.2† "sort and combine": the names lowercased, sorted, each once
/// with its combined value.
fn sort_and_combine(list: &[(String, String)]) -> Vec<(String, String)> {
    let mut names: Vec<String> = list.iter().map(|(n, _)| n.to_ascii_lowercase()).collect();
    names.sort();
    names.dedup();
    names
        .into_iter()
        .filter_map(|n| get_header(list, &n).map(|v| (n, v)))
        .collect()
}

/// The page's document URL.
fn document_url(scope: &mut Scope<'_>) -> Result<ParsedUrl> {
    Ok(clazel_url::url::record::clone_url(&page::page(scope)?.url))
}

/// "Encoding-parsing a URL" `text` relative to the document's base URL
/// (HTML §2.4.?†; Fetch's `Request` constructor step "Let parsedURL be the
/// result of parsing input with baseURL").
fn parse_url(scope: &mut Scope<'_>, text: &str) -> Result<Option<ParsedUrl>> {
    let base = dom::document_base_url(arena(scope)?);
    Ok(dom::parse_url(&dom::cps(text), base.as_ref()))
}

/// HTML §7.1.1† "same origin" for two URLs' origins: a tuple origin
/// (`http`, `https`) is its scheme, host and port; any other URL's origin
/// is opaque, the same as nothing.
fn same_origin(a: &ParsedUrl, b: &ParsedUrl) -> bool {
    let tuple = |u: &ParsedUrl| {
        u.host.is_some()
            && ["http", "https"]
                .iter()
                .any(|s| u.scheme.iter().copied().eq(s.chars().map(u32::from)))
    };
    tuple(a)
        && tuple(b)
        && a.scheme == b.scheme
        && a.host.as_ref().map(|h| h.serialize()) == b.host.as_ref().map(|h| h.serialize())
        && a.port == b.port
}

/// Encoding §6† "UTF-8 decode": a leading byte order mark is skipped, and
/// the rest decoded with replacement.
fn utf8_decode(bytes: &[u8]) -> Vec<u16> {
    let rest = bytes.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(bytes);
    page::points_to_units(&clazel_encoding::utf8::decode::decode_without_bom(rest))
}

/// Infra §? "parse JSON bytes to a JavaScript value": UTF-8 decode, then
/// `JSON.parse` (the realm's own, as installed).
fn parse_json<'s>(scope: &mut Scope<'s>, bytes: &[u8]) -> Result<Local<'s>> {
    let text = utf8_decode(bytes);
    let text = scope.string_utf16(&text);
    let parse = shared(scope, |s| s.json_parse.clone())?;
    let parse = scope.local(&parse)?;
    let undefined = scope.undefined();
    scope.call(parse, undefined, &[text])
}

/// A new object whose prototype is the shared one `which` picks.
fn host_object<'s>(
    scope: &mut Scope<'s>,
    which: fn(&Shared) -> &Handle,
    data: impl HostObject,
) -> Result<Local<'s>> {
    let proto = shared(scope, |s| which(s).clone())?;
    let proto = scope.local(&proto)?;
    scope.new_host_object(Some(proto), data)
}

/// A new `Headers` object with `list` and `guard`.
fn new_headers<'s>(
    scope: &mut Scope<'s>,
    list: Vec<(String, String)>,
    guard: Guard,
) -> Result<Local<'s>> {
    host_object(scope, |s| &s.headers_proto, HeadersData { list, guard })
}

/// Fetch §5.2† "fill" a `Headers` object's list from a `HeadersInit`: a
/// `Headers` object (its list), a sequence of pairs ("If header's size is
/// not 2, then throw a TypeError"), or a record (each own enumerable key).
fn fill_headers(scope: &mut Scope<'_>, init: Local<'_>) -> Result<Vec<(String, String)>> {
    let mut list: Vec<(String, String)> = Vec::new();
    if is_nullish(scope, init) {
        return Ok(list);
    }
    if !is_object(scope, init) {
        return Err(type_error(scope, "HeadersInit is not an object"));
    }
    if let Ok(h) = scope.host_data::<HeadersData>(init) {
        return Ok(h.list.clone());
    }
    let mut pairs: Vec<(Local<'_>, Local<'_>)> = Vec::new();
    if scope.is_array(init)? {
        let len = scope.get(init, Key::from("length"))?;
        let len = scope.to_number(len)?;
        let n = if len.is_finite() && len > 0.0 {
            len.min(f64::from(u32::MAX)) as u32
        } else {
            0
        };
        for i in 0..n {
            let pair = scope.get(init, Key::Index(i))?;
            if !is_object(scope, pair) || !scope.is_array(pair)? {
                return Err(type_error(scope, "a header is not a [name, value] pair"));
            }
            let size = scope.get(pair, Key::from("length"))?;
            if scope.to_number(size)? != 2.0 {
                return Err(type_error(scope, "a header is not a [name, value] pair"));
            }
            let name = scope.get(pair, Key::Index(0))?;
            let value = scope.get(pair, Key::Index(1))?;
            pairs.push((name, value));
        }
    } else {
        let keys = shared(scope, |s| s.object_keys.clone())?;
        let keys = scope.local(&keys)?;
        let undefined = scope.undefined();
        let keys = scope.call(keys, undefined, &[init])?;
        let len = scope.get(keys, Key::from("length"))?;
        let len = scope.to_number(len)?;
        let n = if len.is_finite() && len > 0.0 {
            len.min(f64::from(u32::MAX)) as u32
        } else {
            0
        };
        for i in 0..n {
            let name = scope.get(keys, Key::Index(i))?;
            let value = scope.get(init, Key::Value(name))?;
            pairs.push((name, value));
        }
    }
    for (name, value) in pairs {
        let name = byte_string(scope, name)?;
        let value = byte_string(scope, value)?;
        append_checked(scope, &mut list, &name, &value)?;
    }
    Ok(list)
}

/// Fetch §5.2† "append" (name, value) to a `Headers` list: "1. Normalize
/// value. 2. If validating (name, value) for headers returns false, then
/// return. ... 4. Append (name, value) to headers's header list." Validating
/// is "If name is not a header name or value is not a header value, then
/// throw a TypeError"; the guard checks are the caller's.
fn append_checked(
    scope: &mut Scope<'_>,
    list: &mut Vec<(String, String)>,
    name: &str,
    value: &str,
) -> Result<()> {
    let value = normalize_value(value);
    if !is_token(name) || !is_value(&value) {
        return Err(type_error(scope, "not a valid header name or value"));
    }
    list.push((name.to_owned(), value));
    Ok(())
}

// ---- Installation ---------------------------------------------------------------

/// Defines `fetch`, `Headers`, `Response` and `XMLHttpRequest` on `global`.
pub(crate) fn install(scope: &mut Scope<'_>, global: Local<'_>) -> Result<()> {
    // The built-ins the natives call, as the realm has them now.
    let json = scope.get(global, Key::from("JSON"))?;
    let json_parse = scope.get(json, Key::from("parse"))?;
    let object = scope.get(global, Key::from("Object"))?;
    let object_keys = scope.get(object, Key::from("keys"))?;
    let array = scope.get(global, Key::from("Array"))?;
    let array_proto = scope.get(array, Key::from("prototype"))?;
    let array_values = scope.get(array_proto, Key::from("values"))?;
    let symbol = scope.get(global, Key::from("Symbol"))?;
    let iterator = scope.get(symbol, Key::from("iterator"))?;

    let headers_proto = install_headers(scope, global, iterator)?;
    let response_proto = install_response(scope, global)?;
    let (xhr_proto, upload_proto) = install_xhr(scope, global)?;
    let event_proto = install_event(scope)?;
    scope.define_method(global, "fetch", 1, fetch)?;

    let s = Shared {
        headers_proto: scope.persist(headers_proto),
        response_proto: scope.persist(response_proto),
        xhr_proto: scope.persist(xhr_proto),
        event_proto: scope.persist(event_proto),
        upload_proto: scope.persist(upload_proto),
        json_parse: scope.persist(json_parse),
        object_keys: scope.persist(object_keys),
        array_values: scope.persist(array_values),
    };
    state(scope)?.api.shared = Some(s);
    Ok(())
}

/// An interface object and its prototype (WebIDL §3.7†, in the shape the
/// engine can make): `name` on the global object (writable, configurable,
/// not enumerable), `prototype` (not writable), and the prototype's
/// `constructor`.
fn interface<'s>(
    scope: &mut Scope<'s>,
    global: Local<'_>,
    name: &str,
    length: u32,
    constructor: impl for<'a> Fn(&mut Scope<'a>, &Args<'a>) -> Result<Local<'a>> + Send + Sync + 'static,
) -> Result<(Local<'s>, Local<'s>)> {
    let proto = scope.new_object()?;
    let ctor = scope.function(name, length, Callable::Constructor, constructor)?;
    scope.define_property(
        ctor,
        Key::from("prototype"),
        PropertyDescriptor {
            value: Some(proto),
            writable: Some(false),
            enumerable: Some(false),
            configurable: Some(false),
            ..PropertyDescriptor::default()
        },
    )?;
    scope.define_property(
        proto,
        Key::from("constructor"),
        PropertyDescriptor {
            value: Some(ctor),
            writable: Some(true),
            enumerable: Some(false),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;
    scope.define_property(
        global,
        Key::from(name),
        PropertyDescriptor {
            value: Some(ctor),
            writable: Some(true),
            enumerable: Some(false),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;
    Ok((ctor, proto))
}

/// A read-only attribute of a prototype: an accessor, enumerable and
/// configurable (WebIDL §3.7.6†).
fn attribute(
    scope: &mut Scope<'_>,
    proto: Local<'_>,
    name: &str,
    getter: impl for<'a> Fn(&mut Scope<'a>, &Args<'a>) -> Result<Local<'a>> + Send + Sync + 'static,
) -> Result<()> {
    scope.define_accessor(proto, name, getter, None, true, true)
}

/// A read-write attribute of a prototype.
fn attribute_rw(
    scope: &mut Scope<'_>,
    proto: Local<'_>,
    name: &str,
    getter: impl for<'a> Fn(&mut Scope<'a>, &Args<'a>) -> Result<Local<'a>> + Send + Sync + 'static,
    setter: impl for<'a> Fn(&mut Scope<'a>, &Args<'a>) -> Result<Local<'a>> + Send + Sync + 'static,
) -> Result<()> {
    let setter: std::sync::Arc<clazel_js::NativeFn> = std::sync::Arc::new(setter);
    scope.define_accessor(proto, name, getter, Some(setter), true, true)
}

// ---- Headers --------------------------------------------------------------------

fn install_headers<'s>(
    scope: &mut Scope<'s>,
    global: Local<'_>,
    iterator: Local<'_>,
) -> Result<Local<'s>> {
    // Fetch §5.2† `new Headers(init)`: "1. Set this's guard to "none".
    // 2. If init is given, then fill this with init."
    let (_, proto) = interface(scope, global, "Headers", 0, |scope, args| {
        let Some(nt) = args.new_target() else {
            return Err(type_error(scope, "Headers must be called with new"));
        };
        let list = fill_headers(scope, args.get(0))?;
        let fallback = shared(scope, |s| s.headers_proto.clone())?;
        let fallback = scope.local(&fallback)?;
        let proto = scope.get_prototype_from_constructor(nt, fallback)?;
        scope.new_host_object(
            Some(proto),
            HeadersData {
                list,
                guard: Guard::None,
            },
        )
    })?;
    // `append(name, value)`: "Append (name, value) to this." ("If headers's
    // guard is "immutable", then throw a TypeError.")
    scope.define_method(proto, "append", 2, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        let value = byte_string(scope, args.get(1))?;
        let (mut list, guard) =
            with_data::<HeadersData, _>(scope, this, |h| (core::mem::take(&mut h.list), h.guard))?;
        let r = if guard == Guard::Immutable {
            Err(type_error(scope, "the headers are immutable"))
        } else {
            append_checked(scope, &mut list, &name, &value)
        };
        with_data::<HeadersData, _>(scope, this, |h| h.list = list)?;
        r.map(|()| scope.undefined())
    })?;
    // `delete(name)`: "1. If validating (name, ``) for this returns false,
    // then return. ... 3. If this's header list does not contain name, then
    // return. 4. Delete name from this's header list."
    scope.define_method(proto, "delete", 1, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        if !is_token(&name) {
            return Err(type_error(scope, "not a valid header name"));
        }
        let guard = with_data::<HeadersData, _>(scope, this, |h| h.guard)?;
        if guard == Guard::Immutable {
            return Err(type_error(scope, "the headers are immutable"));
        }
        with_data::<HeadersData, _>(scope, this, |h| {
            h.list.retain(|(n, _)| !same_name(n, &name))
        })?;
        Ok(scope.undefined())
    })?;
    // `get(name)`: "1. If name is not a header name, then throw a
    // TypeError. 2. Return the result of getting name from this's header
    // list."
    scope.define_method(proto, "get", 1, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        if !is_token(&name) {
            return Err(type_error(scope, "not a valid header name"));
        }
        match with_data::<HeadersData, _>(scope, this, |h| get_header(&h.list, &name))? {
            Some(v) => Ok(scope.string(&v)),
            None => Ok(scope.null()),
        }
    })?;
    // `has(name)`.
    scope.define_method(proto, "has", 1, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        if !is_token(&name) {
            return Err(type_error(scope, "not a valid header name"));
        }
        let has = with_data::<HeadersData, _>(scope, this, |h| {
            h.list.iter().any(|(n, _)| same_name(n, &name))
        })?;
        Ok(scope.boolean(has))
    })?;
    // `set(name, value)`: "1. Normalize value. 2. If validating (name,
    // value) for this returns false, then return. ... 4. Set (name, value)
    // in this's header list": the first header of that name gets the value,
    // the others are removed; else it is appended.
    scope.define_method(proto, "set", 2, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        let value = normalize_value(&byte_string(scope, args.get(1))?);
        if !is_token(&name) || !is_value(&value) {
            return Err(type_error(scope, "not a valid header name or value"));
        }
        let guard = with_data::<HeadersData, _>(scope, this, |h| h.guard)?;
        if guard == Guard::Immutable {
            return Err(type_error(scope, "the headers are immutable"));
        }
        with_data::<HeadersData, _>(scope, this, |h| {
            match h.list.iter().position(|(n, _)| same_name(n, &name)) {
                Some(i) => {
                    if let Some(slot) = h.list.get_mut(i) {
                        slot.1.clone_from(&value);
                    }
                    let mut seen = 0usize;
                    h.list.retain(|(n, _)| {
                        if same_name(n, &name) {
                            seen = seen.saturating_add(1);
                            seen == 1
                        } else {
                            true
                        }
                    });
                }
                None => h.list.push((name.clone(), value.clone())),
            }
        })?;
        Ok(scope.undefined())
    })?;
    // `forEach(callback, thisArg)` (WebIDL §3.7.9.1†): each pair of the
    // sorted and combined list, as (value, name, this).
    scope.define_method(proto, "forEach", 1, |scope, args| {
        let this = args.this();
        let callback = args.get(0);
        if !scope.is_callable(callback) {
            return Err(type_error(scope, "forEach's callback is not a function"));
        }
        let pairs = with_data::<HeadersData, _>(scope, this, |h| sort_and_combine(&h.list))?;
        let this_arg = args.get(1);
        for (name, value) in pairs {
            let v = scope.string(&value);
            let n = scope.string(&name);
            scope.call(callback, this_arg, &[v, n, this])?;
        }
        Ok(scope.undefined())
    })?;
    // The iterators (WebIDL §3.7.9†: `entries`, `keys`, `values` and
    // `@@iterator`, which is `entries`): over a snapshot (module docs).
    for (method, which) in [("entries", 0u8), ("keys", 1), ("values", 2)] {
        scope.define_method(proto, method, 0, move |scope, args| {
            headers_iterator(scope, args.this(), which)
        })?;
    }
    let entries = scope.get(proto, Key::from("entries"))?;
    scope.define_property(
        proto,
        Key::Value(iterator),
        PropertyDescriptor {
            value: Some(entries),
            writable: Some(true),
            enumerable: Some(false),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;
    Ok(proto)
}

/// An iterator over the sorted and combined list of the `Headers` `this`:
/// its pairs (0), names (1) or values (2).
fn headers_iterator<'s>(scope: &mut Scope<'s>, this: Local<'s>, which: u8) -> Result<Local<'s>> {
    let pairs = with_data::<HeadersData, _>(scope, this, |h| sort_and_combine(&h.list))?;
    let mut items: Vec<Local<'_>> = Vec::with_capacity(pairs.len());
    for (name, value) in pairs {
        let n = scope.string(&name);
        let v = scope.string(&value);
        items.push(match which {
            0 => scope.new_array_from(&[n, v])?,
            1 => n,
            _ => v,
        });
    }
    let array = scope.new_array_from(&items)?;
    let values = shared(scope, |s| s.array_values.clone())?;
    let values = scope.local(&values)?;
    scope.call(values, array, &[])
}

// ---- Response -------------------------------------------------------------------

/// Fetch §5.? "extract" a body from `BodyInit` (module docs, "Bodies"): an
/// `ArrayBuffer`'s bytes with no type, or the string's UTF-8 with
/// `text/plain;charset=UTF-8`. Null for undefined or null.
fn extract_body(
    scope: &mut Scope<'_>,
    body: Local<'_>,
) -> Result<Option<(Vec<u8>, Option<String>)>> {
    if is_nullish(scope, body) {
        return Ok(None);
    }
    if is_object(scope, body)
        && let Ok(bytes) = scope.array_buffer_bytes(body)
    {
        return Ok(Some((bytes.to_vec(), None)));
    }
    let text = usv_string(scope, body)?;
    Ok(Some((
        text.into_bytes(),
        Some("text/plain;charset=UTF-8".to_owned()),
    )))
}

/// A "null body status" (Fetch §2.2†): 101, 103, 204, 205 or 304.
fn null_body_status(status: u16) -> bool {
    matches!(status, 101 | 103 | 204 | 205 | 304)
}

fn install_response<'s>(scope: &mut Scope<'s>, global: Local<'_>) -> Result<Local<'s>> {
    // Fetch §5.5† `new Response(body, init)`: "1. Set this's response to a
    // new response. 2. Set this's headers to a new Headers object ... whose
    // guard is "response". 3. Let bodyWithType be null. 4. If body is
    // non-null, then set bodyWithType to the result of extracting body. 5.
    // Perform initialize a response given this, init, and bodyWithType."
    let (ctor, proto) = interface(scope, global, "Response", 0, |scope, args| {
        let Some(nt) = args.new_target() else {
            return Err(type_error(scope, "Response must be called with new"));
        };
        let body = extract_body(scope, args.get(0))?;
        let init = args.get(1);
        // "Initialize a response": "1. If init["status"] is not in the
        // range 200 to 599, inclusive, then throw a RangeError. 2. If
        // init["statusText"] is not the empty string and does not match the
        // reason-phrase token production, then throw a TypeError. ... 4.
        // Set response's response's status to init["status"]. 5. Set ...
        // status message to init["statusText"]. 6. If init["headers"]
        // exists, then fill response's headers with init["headers"]. 7. If
        // body was given, then: 1. If response's status is a null body
        // status, then throw a TypeError. ... 3. If body's type is non-null
        // and response's header list does not contain `Content-Type`, then
        // append (`Content-Type`, body's type)."
        let (mut status, mut status_text, mut list) = (200u16, String::new(), Vec::new());
        if !is_nullish(scope, init) {
            if !is_object(scope, init) {
                return Err(type_error(scope, "ResponseInit is not an object"));
            }
            let s = scope.get(init, Key::from("status"))?;
            if !is_nullish(scope, s) {
                let n = scope.to_number(s)?;
                if !(200.0..=599.0).contains(&n) {
                    return Err(scope.throw_error(
                        ErrorKind::RangeError,
                        "a Response's status is from 200 to 599",
                    ));
                }
                status = n as u16;
            }
            let t = scope.get(init, Key::from("statusText"))?;
            if !is_nullish(scope, t) {
                status_text = byte_string(scope, t)?;
                if status_text.contains(['\r', '\n']) {
                    return Err(type_error(scope, "not a valid status message"));
                }
            }
            let h = scope.get(init, Key::from("headers"))?;
            list = fill_headers(scope, h)?;
        }
        let body = match body {
            None => Body::Null,
            Some((bytes, ty)) => {
                if null_body_status(status) {
                    return Err(type_error(scope, "a null body status with a body"));
                }
                if let Some(ty) = ty
                    && get_header(&list, "content-type").is_none()
                {
                    list.push(("Content-Type".to_owned(), ty));
                }
                Body::Done(bytes)
            }
        };
        let headers = new_headers(scope, list, Guard::None)?;
        let headers = scope.persist(headers);
        let fallback = shared(scope, |s| s.response_proto.clone())?;
        let fallback = scope.local(&fallback)?;
        let proto = scope.get_prototype_from_constructor(nt, fallback)?;
        scope.new_host_object(
            Some(proto),
            ResponseData {
                kind: "default",
                url: String::new(),
                status,
                status_text,
                headers,
                body,
                used: false,
            },
        )
    })?;
    // `Response.error()`: "a new Response object, given a new network
    // error, "immutable"": type "error", status 0.
    scope.define_method(ctor, "error", 0, |scope, _args| {
        let headers = new_headers(scope, Vec::new(), Guard::Immutable)?;
        let headers = scope.persist(headers);
        host_object(
            scope,
            |s| &s.response_proto,
            ResponseData {
                kind: "error",
                url: String::new(),
                status: 0,
                status_text: String::new(),
                headers,
                body: Body::Null,
                used: false,
            },
        )
    })?;
    attribute(scope, proto, "type", |scope, args| {
        let k = with_data::<ResponseData, _>(scope, args.this(), |r| r.kind)?;
        Ok(scope.string(k))
    })?;
    attribute(scope, proto, "url", |scope, args| {
        let u = with_data::<ResponseData, _>(scope, args.this(), |r| r.url.clone())?;
        Ok(scope.string(&u))
    })?;
    attribute(scope, proto, "redirected", |scope, args| {
        with_data::<ResponseData, _>(scope, args.this(), |_| ())?;
        Ok(scope.boolean(false))
    })?;
    attribute(scope, proto, "status", |scope, args| {
        let s = with_data::<ResponseData, _>(scope, args.this(), |r| r.status)?;
        Ok(scope.number(f64::from(s)))
    })?;
    // `ok`: "true if this's response's status is an ok status" (200 to 299).
    attribute(scope, proto, "ok", |scope, args| {
        let s = with_data::<ResponseData, _>(scope, args.this(), |r| r.status)?;
        Ok(scope.boolean((200..=299).contains(&s)))
    })?;
    attribute(scope, proto, "statusText", |scope, args| {
        let t = with_data::<ResponseData, _>(scope, args.this(), |r| r.status_text.clone())?;
        Ok(scope.string(&t))
    })?;
    attribute(scope, proto, "headers", |scope, args| {
        let h = with_data::<ResponseData, _>(scope, args.this(), |r| r.headers.clone())?;
        scope.local(&h)
    })?;
    // `body`: null (module docs: no streams).
    attribute(scope, proto, "body", |scope, args| {
        with_data::<ResponseData, _>(scope, args.this(), |_| ())?;
        Ok(scope.null())
    })?;
    // `bodyUsed`: "true if this's body is non-null and this's body's
    // stream is disturbed".
    attribute(scope, proto, "bodyUsed", |scope, args| {
        let u = with_data::<ResponseData, _>(scope, args.this(), |r| r.used)?;
        Ok(scope.boolean(u))
    })?;
    for (name, how) in [
        ("text", Consume::Text),
        ("json", Consume::Json),
        ("arrayBuffer", Consume::ArrayBuffer),
    ] {
        scope.define_method(proto, name, 0, move |scope, args| {
            consume_body(scope, args.this(), how)
        })?;
    }
    // `clone()`: "1. If this is unusable, then throw a TypeError. 2. Let
    // clonedResponse be the result of cloning this's response. 3. Return
    // the result of creating a Response object, given clonedResponse,
    // this's headers's guard, and this's relevant realm."
    scope.define_method(proto, "clone", 0, |scope, args| {
        let this = args.this();
        let (kind, url, status, status_text, headers, body, used) =
            with_data::<ResponseData, _>(scope, this, |r| {
                (
                    r.kind,
                    r.url.clone(),
                    r.status,
                    r.status_text.clone(),
                    r.headers.clone(),
                    r.body.clone(),
                    r.used,
                )
            })?;
        if used {
            return Err(type_error(scope, "the body has been used"));
        }
        let headers = scope.local(&headers)?;
        let (list, guard) =
            with_data::<HeadersData, _>(scope, headers, |h| (h.list.clone(), h.guard))?;
        let headers = new_headers(scope, list, guard)?;
        let headers = scope.persist(headers);
        let clone = host_object(
            scope,
            |s| &s.response_proto,
            ResponseData {
                kind,
                url,
                status,
                status_text,
                headers,
                body: body.clone(),
                used: false,
            },
        )?;
        // A body still arriving arrives in the clone too.
        if let Body::Pending(id) = body {
            let handle = scope.persist(clone);
            if let Some(InFlight {
                owner: Owner::Fetch { responses, .. },
                ..
            }) = state(scope)?.api.in_flight.get_mut(&id)
            {
                responses.push(handle);
            }
        }
        Ok(clone)
    })?;
    Ok(proto)
}

/// Fetch §5.1† "consume body" (object, convertBytesToJSValue): "1. If
/// object is unusable, then return a promise rejected with a TypeError. 2.
/// Let promise be a new promise. ... 5. ... fully read object's body",
/// then resolve the promise with the bytes converted, or reject it with
/// what the conversion threw (and with a `TypeError` if reading fails).
fn consume_body<'s>(scope: &mut Scope<'s>, this: Local<'s>, how: Consume) -> Result<Local<'s>> {
    let (body, used) = with_data::<ResponseData, _>(scope, this, |r| (r.body.clone(), r.used))?;
    let (promise, resolvers) = scope.new_promise()?;
    if used {
        let e = type_error(scope, "the body has been used");
        reject_with(scope, &resolvers, e)?;
        return Ok(promise);
    }
    // "Disturbed": a null body is never used.
    if !matches!(body, Body::Null) {
        with_data::<ResponseData, _>(scope, this, |r| r.used = true)?;
    }
    match body {
        Body::Null => settle_body(scope, &resolvers, how, Some(&[]))?,
        Body::Done(bytes) => settle_body(scope, &resolvers, how, Some(&bytes))?,
        Body::Failed => settle_body(scope, &resolvers, how, None)?,
        Body::Pending(id) => {
            if let Some(InFlight {
                owner: Owner::Fetch { waiters, .. },
                ..
            }) = state(scope)?.api.in_flight.get_mut(&id)
            {
                waiters.push((resolvers, how));
            }
        }
    }
    Ok(promise)
}

/// Rejects `resolvers`' promise with the thrown value of `e` (an engine
/// error that is not a thrown value is returned).
fn reject_with(scope: &mut Scope<'_>, resolvers: &Resolvers, e: Error) -> Result<()> {
    match e {
        Error::Thrown(ex) => {
            let v = scope.exception_value(&ex)?;
            scope.reject_promise(resolvers, v)
        }
        other => Err(other),
    }
}

/// Settles a body read: `bytes` converted as `how` says, or (`None`, the
/// read failed) a `TypeError`.
fn settle_body(
    scope: &mut Scope<'_>,
    resolvers: &Resolvers,
    how: Consume,
    bytes: Option<&[u8]>,
) -> Result<()> {
    let Some(bytes) = bytes else {
        let e = type_error(scope, "the body could not be read: a network error");
        return reject_with(scope, resolvers, e);
    };
    let value = match how {
        Consume::Text => {
            let units = utf8_decode(bytes);
            Ok(scope.string_utf16(&units))
        }
        Consume::Json => parse_json(scope, bytes),
        Consume::ArrayBuffer => scope.new_array_buffer(bytes.to_vec()),
    };
    match value {
        Ok(v) => scope.resolve_promise(resolvers, v),
        Err(e) => reject_with(scope, resolvers, e),
    }
}

// ---- fetch() --------------------------------------------------------------------

/// What a request is, before it has an id.
struct Prepared {
    method: String,
    url: ParsedUrl,
    headers: Vec<(String, String)>,
    body: Option<(Vec<u8>, Option<String>)>,
    mode: ApiMode,
}

/// The `Request` constructor's steps that `fetch(input, init)` needs
/// (Fetch §5.4† `new Request(input, init)`, module docs: there is no
/// `Request` object), each failure a thrown `TypeError` (or `AbortError`).
fn prepare(scope: &mut Scope<'_>, input: Local<'_>, init: Local<'_>) -> Result<Prepared> {
    // 5. If input is a string, then: 1. Let parsedURL be the result of
    // parsing input with baseURL. 2. If parsedURL is failure, then throw a
    // TypeError. 3. If parsedURL includes credentials, then throw a
    // TypeError.
    let text = usv_string(scope, input)?;
    let Some(mut url) = parse_url(scope, &text)? else {
        return Err(type_error(scope, "fetch: not a valid URL"));
    };
    if !url.username.is_empty() || !url.password.is_empty() {
        return Err(type_error(scope, "fetch: the URL includes credentials"));
    }
    // A request's URL has no fragment on the wire.
    url.fragment = None;
    let mut method = "GET".to_owned();
    let mut headers = Vec::new();
    let mut body = None;
    let mut mode = ApiMode::Cors;
    if !is_nullish(scope, init) {
        if !is_object(scope, init) {
            return Err(type_error(scope, "RequestInit is not an object"));
        }
        // 23. If init["mode"] exists, then: "If mode is "navigate", then
        // throw a TypeError."
        let m = scope.get(init, Key::from("mode"))?;
        if !is_nullish(scope, m) {
            mode = match usv_string(scope, m)?.as_str() {
                "same-origin" => ApiMode::SameOrigin,
                "cors" => ApiMode::Cors,
                "no-cors" => ApiMode::NoCors,
                _ => return Err(type_error(scope, "fetch: not a valid mode")),
            };
        }
        // The enumerations the kernel decides (module docs): checked only.
        for (member, values) in [
            ("credentials", &["omit", "same-origin", "include"][..]),
            ("redirect", &["follow", "error", "manual"][..]),
            (
                "cache",
                &[
                    "default",
                    "no-store",
                    "reload",
                    "no-cache",
                    "force-cache",
                    "only-if-cached",
                ][..],
            ),
        ] {
            let v = scope.get(init, Key::from(member))?;
            if !is_nullish(scope, v) {
                let v = usv_string(scope, v)?;
                if !values.contains(&v.as_str()) {
                    return Err(type_error(scope, "fetch: not a valid RequestInit value"));
                }
            }
        }
        // 25. If init["method"] exists, then: "1. Let method be
        // init["method"]. 2. If method is not a method or method is a
        // forbidden method, then throw a TypeError. 3. Normalize method."
        let m = scope.get(init, Key::from("method"))?;
        if !is_nullish(scope, m) {
            let m = byte_string(scope, m)?;
            if !is_token(&m)
                || ["CONNECT", "TRACE", "TRACK"]
                    .iter()
                    .any(|f| m.eq_ignore_ascii_case(f))
            {
                return Err(type_error(scope, "fetch: not a valid method"));
            }
            method = normalize_method(&m);
        }
        // 26. If init["signal"] exists, then set signal to it; 29. "If
        // signal is not null ... if signal is aborted": the AbortError of
        // `fetch()` step 4 ("Abort the fetch() call with p, request, null,
        // and requestObject's signal's abort reason").
        let signal = scope.get(init, Key::from("signal"))?;
        if is_object(scope, signal) {
            let aborted = scope.get(signal, Key::from("aborted"))?;
            if scope.to_boolean(aborted) {
                return Err(dom_error(
                    scope,
                    DomErrorName::AbortError,
                    "fetch: the signal is aborted",
                ));
            }
        }
        // 32. "If init["headers"] exists, then set headers to
        // init["headers"]": filled into the request's header list.
        let h = scope.get(init, Key::from("headers"))?;
        headers = fill_headers(scope, h)?;
        // 35. "If either init["body"] exists and is non-null or
        // inputBody is non-null, and request's method is `GET` or `HEAD`,
        // then throw a TypeError." 36 to 38: extract the body, and set
        // `Content-Type` if the author did not.
        let b = scope.get(init, Key::from("body"))?;
        body = extract_body(scope, b)?;
        if body.is_some() && (method == "GET" || method == "HEAD") {
            return Err(type_error(
                scope,
                "fetch: a GET or HEAD request has no body",
            ));
        }
    }
    // 33. "If this's request's mode is "no-cors", then: If this's request's
    // method is not a CORS-safelisted method, then throw a TypeError."
    if mode == ApiMode::NoCors && !["GET", "HEAD", "POST"].contains(&method.as_str()) {
        return Err(type_error(
            scope,
            "fetch: a no-cors request's method is GET, HEAD or POST",
        ));
    }
    Ok(Prepared {
        method,
        url,
        headers,
        body,
        mode,
    })
}

/// Fetch §2.2.1† "normalize" a method: `DELETE`, `GET`, `HEAD`,
/// `OPTIONS`, `POST` and `PUT` byte-uppercased; others as they are.
fn normalize_method(m: &str) -> String {
    let upper = m.to_ascii_uppercase();
    if ["DELETE", "GET", "HEAD", "OPTIONS", "POST", "PUT"].contains(&upper.as_str()) {
        upper
    } else {
        m.to_owned()
    }
}

/// Queues `prepared` for the embedder under a new id, waited for by
/// `owner`. `None` if the page has [`MAX_IN_FLIGHT`] requests in flight or
/// the request cannot be put on the wire (module docs).
fn send_request(scope: &mut Scope<'_>, prepared: Prepared, owner: Owner) -> Result<Option<u64>> {
    let Prepared {
        method,
        url,
        mut headers,
        body,
        mode,
    } = prepared;
    // `Content-Type` travels in its own field of the message.
    let author_type = get_header(&headers, "content-type");
    headers.retain(|(n, _)| !same_name(n, "content-type"));
    let (body, content_type) = match body {
        Some((bytes, ty)) => (bytes, author_type.or(ty).unwrap_or_default()),
        None => (Vec::new(), String::new()),
    };
    let text_only = headers
        .iter()
        .chain(core::iter::once(&(String::new(), content_type.clone())))
        .all(|(n, v)| n.is_ascii() && v.is_ascii());
    let url = dom::serialize(&url);
    let st = state(scope)?;
    if !text_only || st.api.in_flight.len() >= MAX_IN_FLIGHT {
        return Ok(None);
    }
    let id = st.next_fetch;
    st.next_fetch = st.next_fetch.saturating_add(1);
    st.api.outgoing.push(ApiRequest {
        id,
        method,
        url: url.clone(),
        headers,
        content_type,
        body,
        mode,
    });
    st.api.in_flight.insert(
        id,
        InFlight {
            owner,
            url,
            responded: false,
            body: Vec::new(),
        },
    );
    Ok(Some(id))
}

/// Fetch §5† `fetch(input, init)`: "1. Let p be a new promise. 2. Let
/// requestObject be the result of invoking the initial value of Request as
/// constructor with input and init as arguments. If this throws an
/// exception, reject p with it and return p. ... 12. Set controller to the
/// result of calling fetch given request and processResponse ... 13. Return
/// p." The rest is [`network_task`].
fn fetch<'s>(scope: &mut Scope<'s>, args: &Args<'s>) -> Result<Local<'s>> {
    let (promise, resolvers) = scope.new_promise()?;
    let prepared = match prepare(scope, args.get(0), args.get(1)) {
        Ok(p) => p,
        Err(e) => {
            reject_with(scope, &resolvers, e)?;
            return Ok(promise);
        }
    };
    let doc = document_url(scope)?;
    let cross_origin = !same_origin(&prepared.url, &doc);
    let owner = Owner::Fetch {
        promise: Some(resolvers.clone()),
        responses: Vec::new(),
        waiters: Vec::new(),
        mode: prepared.mode,
        cross_origin,
    };
    if send_request(scope, prepared, owner)?.is_none() {
        let e = type_error(scope, "Failed to fetch: a network error");
        reject_with(scope, &resolvers, e)?;
    }
    Ok(promise)
}

// ---- The network's tasks -----------------------------------------------------------

/// Queues `event` for the request `id` as a task on the networking task
/// source (module docs); `Err` only for an engine failure. If the task
/// queues are full, the event is handled at once, as a task of its own.
pub(crate) fn queue_event(scope: &mut Scope<'_>, id: u64, event: ApiEvent) -> Result<bool> {
    let st = state(scope)?;
    if !st.api.in_flight.contains_key(&id) {
        return Ok(false);
    }
    st.api.events.push_back((id, event));
    let cid = st.next_callback;
    st.next_callback = st.next_callback.saturating_add(1);
    st.callbacks.insert(cid, super::bound::Callback::Network);
    if st
        .event_loop
        .queue_task(TaskSource::Networking, CallbackId(cid))
        .is_err()
    {
        st.callbacks.remove(&cid);
        network_task(scope)?;
    }
    Ok(true)
}

/// The task of the oldest queued network event: what Fetch's
/// processResponse, processResponseBody and the network error do for the
/// `fetch()` call or the `XMLHttpRequest` that made the request.
pub(crate) fn network_task(scope: &mut Scope<'_>) -> Result<()> {
    let Some((id, event)) = state(scope)?.api.events.pop_front() else {
        return Ok(());
    };
    let st = state(scope)?;
    let Some(entry) = st.api.in_flight.get_mut(&id) else {
        return Ok(());
    };
    let xhr = match &entry.owner {
        Owner::Xhr(h) => Some(h.clone()),
        Owner::Fetch { .. } => None,
    };
    match xhr {
        Some(xhr) => xhr_event(scope, id, &xhr, event),
        None => fetch_event(scope, id, event),
    }?;
    super::element::clean_up_after_running_script(scope)
}

/// A network event for a `fetch()` call.
fn fetch_event(scope: &mut Scope<'_>, id: u64, event: ApiEvent) -> Result<()> {
    match event {
        // processResponse: "4. Set responseObject to the result of creating
        // a Response object, given response, "immutable", and
        // relevantRealm. 5. Resolve p with responseObject."
        ApiEvent::Response {
            status,
            content_type,
        } => {
            let Some(entry) = state(scope)?.api.in_flight.get_mut(&id) else {
                return Ok(());
            };
            entry.responded = true;
            let url = entry.url.clone();
            let Owner::Fetch {
                promise,
                mode,
                cross_origin,
                ..
            } = &mut entry.owner
            else {
                return Ok(());
            };
            let (promise, mode, cross_origin) = (promise.take(), *mode, *cross_origin);
            let opaque = mode == ApiMode::NoCors && cross_origin;
            let kind = if opaque {
                "opaque"
            } else if cross_origin {
                "cors"
            } else {
                "basic"
            };
            let list = if opaque || content_type.is_empty() {
                Vec::new()
            } else {
                vec![(
                    "content-type".to_owned(),
                    String::from_utf8_lossy(&content_type).into_owned(),
                )]
            };
            let headers = new_headers(scope, list, Guard::Immutable)?;
            let headers = scope.persist(headers);
            let response = host_object(
                scope,
                |s| &s.response_proto,
                ResponseData {
                    kind,
                    url: if opaque { String::new() } else { url },
                    status: if opaque { 0 } else { status },
                    status_text: String::new(),
                    headers,
                    body: Body::Pending(id),
                    used: false,
                },
            )?;
            let handle = scope.persist(response);
            if let Some(InFlight {
                owner: Owner::Fetch { responses, .. },
                ..
            }) = state(scope)?.api.in_flight.get_mut(&id)
            {
                responses.push(handle);
            }
            if let Some(p) = promise {
                scope.resolve_promise(&p, response)?;
            }
            Ok(())
        }
        ApiEvent::Body(bytes) => {
            if let Some(entry) = state(scope)?.api.in_flight.get_mut(&id) {
                entry.body.extend_from_slice(&bytes);
            }
            Ok(())
        }
        // processResponseEndOfBody: the body is whole; the reads waiting
        // for it settle.
        ApiEvent::End => {
            let Some(entry) = state(scope)?.api.in_flight.remove(&id) else {
                return Ok(());
            };
            if !entry.responded {
                return fetch_failed(scope, entry);
            }
            let Owner::Fetch {
                responses, waiters, ..
            } = entry.owner
            else {
                return Ok(());
            };
            for r in responses {
                let r = scope.local(&r)?;
                let body = entry.body.clone();
                with_data::<ResponseData, _>(scope, r, |d| d.body = Body::Done(body))?;
            }
            for (resolvers, how) in waiters {
                settle_body(scope, &resolvers, how, Some(&entry.body))?;
            }
            Ok(())
        }
        ApiEvent::Failed => {
            let Some(entry) = state(scope)?.api.in_flight.remove(&id) else {
                return Ok(());
            };
            fetch_failed(scope, entry)
        }
    }
}

/// A network error for a `fetch()` call: processResponse's "3. If response
/// is a network error, then reject p with a TypeError and abort these
/// steps", and, after the head, every read of the body fails.
fn fetch_failed(scope: &mut Scope<'_>, entry: InFlight) -> Result<()> {
    let Owner::Fetch {
        promise,
        responses,
        waiters,
        ..
    } = entry.owner
    else {
        return Ok(());
    };
    if let Some(p) = promise {
        let e = type_error(scope, "Failed to fetch: a network error");
        reject_with(scope, &p, e)?;
    }
    for r in responses {
        let r = scope.local(&r)?;
        with_data::<ResponseData, _>(scope, r, |d| d.body = Body::Failed)?;
    }
    for (resolvers, how) in waiters {
        settle_body(scope, &resolvers, how, None)?;
    }
    Ok(())
}

// ---- XMLHttpRequest ---------------------------------------------------------------

/// The prototype of the events an `XMLHttpRequest` fires (module docs):
/// `preventDefault` and the propagation methods, which do nothing here (the
/// events are not cancelable and do not propagate).
fn install_event<'s>(scope: &mut Scope<'s>) -> Result<Local<'s>> {
    let proto = scope.new_object()?;
    for name in [
        "preventDefault",
        "stopPropagation",
        "stopImmediatePropagation",
    ] {
        scope.define_method(proto, name, 0, |scope, _args| Ok(scope.undefined()))?;
    }
    Ok(proto)
}

fn install_xhr<'s>(scope: &mut Scope<'s>, global: Local<'_>) -> Result<(Local<'s>, Local<'s>)> {
    // XHR §3.4† `new XMLHttpRequest()`: "Set this's upload object to a new
    // XMLHttpRequestUpload object."
    let (ctor, proto) = interface(scope, global, "XMLHttpRequest", 0, |scope, args| {
        let Some(nt) = args.new_target() else {
            return Err(type_error(scope, "XMLHttpRequest must be called with new"));
        };
        let fallback = shared(scope, |s| s.xhr_proto.clone())?;
        let fallback = scope.local(&fallback)?;
        let proto = scope.get_prototype_from_constructor(nt, fallback)?;
        let xhr = scope.new_host_object(Some(proto), XhrData::new())?;
        let upload = host_object(scope, |s| &s.upload_proto, UploadData)?;
        let upload = scope.persist(upload);
        with_data::<XhrData, _>(scope, xhr, |x| x.upload = Some(upload))?;
        Ok(xhr)
    })?;
    for (name, value) in [
        ("UNSENT", UNSENT),
        ("OPENED", OPENED),
        ("HEADERS_RECEIVED", HEADERS_RECEIVED),
        ("LOADING", LOADING),
        ("DONE", DONE),
    ] {
        for target in [ctor, proto] {
            let v = scope.number(f64::from(value));
            scope.define_property(
                target,
                Key::from(name),
                PropertyDescriptor {
                    value: Some(v),
                    writable: Some(false),
                    enumerable: Some(true),
                    configurable: Some(false),
                    ..PropertyDescriptor::default()
                },
            )?;
        }
    }
    install_xhr_events(scope, proto)?;
    install_xhr_request(scope, proto)?;
    install_xhr_response(scope, proto)?;

    // `XMLHttpRequestUpload` (module docs: it never fires).
    let upload_proto = scope.new_object()?;
    for name in ["addEventListener", "removeEventListener"] {
        scope.define_method(upload_proto, name, 2, |scope, args| {
            with_data::<UploadData, _>(scope, args.this(), |_| ())?;
            Ok(scope.undefined())
        })?;
    }
    Ok((proto, upload_proto))
}

/// The event types whose handlers XHR has (XHR §3.1†
/// `XMLHttpRequestEventTarget`, and `onreadystatechange`).
const XHR_HANDLERS: [&str; 8] = [
    "readystatechange",
    "loadstart",
    "progress",
    "abort",
    "error",
    "load",
    "timeout",
    "loadend",
];

fn install_xhr_events(scope: &mut Scope<'_>, proto: Local<'_>) -> Result<()> {
    // The event handler IDL attributes (HTML §8.1.8.1†): "the getter ...
    // return[s] the event handler's value", the setter replaces it; a
    // non-callable value is null (`EventHandler` is a nullable callback
    // function type, [LegacyTreatNonObjectAsNull]).
    for ty in XHR_HANDLERS {
        attribute_rw(
            scope,
            proto,
            &format!("on{ty}"),
            move |scope, args| handler_get(scope, args, ty),
            move |scope, args| handler_set(scope, args, ty),
        )?;
    }
    // DOM §2.7† `addEventListener(type, callback, options)`: "If callback
    // is null, then return"; a listener with the same type, callback and
    // capture is not added twice; `once` removes it before it is called.
    scope.define_method(proto, "addEventListener", 2, |scope, args| {
        let this = args.this();
        let ty = usv_string(scope, args.get(0))?;
        let callback = args.get(1);
        let options = args.get(2);
        let once = if is_object(scope, options) {
            let o = scope.get(options, Key::from("once"))?;
            scope.to_boolean(o)
        } else {
            false
        };
        if !is_object(scope, callback) {
            with_data::<XhrData, _>(scope, this, |_| ())?;
            return Ok(scope.undefined());
        }
        let existing = with_data::<XhrData, _>(scope, this, |x| {
            x.listeners
                .iter()
                .filter(|l| !l.handler && l.ty == ty)
                .map(|l| l.callback.clone())
                .collect::<Vec<_>>()
        })?;
        for h in existing {
            let l = scope.local(&h)?;
            if scope.strict_equals(l, callback) {
                return Ok(scope.undefined());
            }
        }
        let callback = scope.persist(callback);
        with_data::<XhrData, _>(scope, this, |x| {
            x.listeners.push(Listener {
                ty,
                callback,
                handler: false,
                once,
            });
        })?;
        Ok(scope.undefined())
    })?;
    // `removeEventListener(type, callback, options)`.
    scope.define_method(proto, "removeEventListener", 2, |scope, args| {
        let ty = usv_string(scope, args.get(0))?;
        remove_listener(scope, args.this(), &ty, args.get(1))?;
        Ok(scope.undefined())
    })
}

/// An event handler IDL attribute's getter: the handler, or null.
fn handler_get<'a>(scope: &mut Scope<'a>, args: &Args<'a>, ty: &'static str) -> Result<Local<'a>> {
    let found = with_data::<XhrData, _>(scope, args.this(), |x| {
        x.listeners
            .iter()
            .find(|l| l.handler && l.ty == ty)
            .map(|l| l.callback.clone())
    })?;
    match found {
        Some(h) => scope.local(&h),
        None => Ok(scope.null()),
    }
}

/// An event handler IDL attribute's setter: an object replaces the handler
/// where it is in the list of listeners (or is added at the end), anything
/// else removes it.
fn handler_set<'a>(scope: &mut Scope<'a>, args: &Args<'a>, ty: &'static str) -> Result<Local<'a>> {
    let v = args.get(0);
    let callback = if is_object(scope, v) {
        Some(scope.persist(v))
    } else {
        None
    };
    with_data::<XhrData, _>(scope, args.this(), |x| {
        let at = x.listeners.iter().position(|l| l.handler && l.ty == ty);
        match (at, callback) {
            (Some(i), Some(c)) => {
                if let Some(l) = x.listeners.get_mut(i) {
                    l.callback = c;
                }
            }
            (Some(i), None) => {
                x.listeners.remove(i);
            }
            (None, Some(c)) => x.listeners.push(Listener {
                ty: ty.to_owned(),
                callback: c,
                handler: true,
                once: false,
            }),
            (None, None) => {}
        }
    })?;
    Ok(scope.undefined())
}

/// DOM §2.7† "remove an event listener": the listener of `xhr` (not a
/// handler) with this type and callback, if there is one.
fn remove_listener(
    scope: &mut Scope<'_>,
    xhr: Local<'_>,
    ty: &str,
    callback: Local<'_>,
) -> Result<()> {
    let listeners = with_data::<XhrData, _>(scope, xhr, |x| x.listeners.clone())?;
    let mut keep = Vec::with_capacity(listeners.len());
    for l in listeners {
        let same = !l.handler && l.ty == ty && {
            let c = scope.local(&l.callback)?;
            scope.strict_equals(c, callback)
        };
        if !same {
            keep.push(l);
        }
    }
    with_data::<XhrData, _>(scope, xhr, |x| x.listeners = keep)
}

/// XHR §3.5†: `open`, `setRequestHeader`, `timeout`, `withCredentials`,
/// `upload`, `send` and `abort`.
fn install_xhr_request(scope: &mut Scope<'_>, proto: Local<'_>) -> Result<()> {
    // XHR §3.5.1† `open(method, url, async, username, password)`.
    scope.define_method(proto, "open", 2, |scope, args| {
        let this = args.this();
        with_data::<XhrData, _>(scope, this, |_| ())?;
        // 2. "If method is not a method, then throw a "SyntaxError"
        // DOMException." 3. "If method is a forbidden method, then throw a
        // "SecurityError" DOMException." 4. "Normalize method."
        let method = byte_string(scope, args.get(0))?;
        if !is_token(&method) {
            return Err(dom_error(
                scope,
                DomErrorName::SyntaxError,
                "not a valid method",
            ));
        }
        if ["CONNECT", "TRACE", "TRACK"]
            .iter()
            .any(|f| method.eq_ignore_ascii_case(f))
        {
            return Err(dom_error(
                scope,
                DomErrorName::SecurityError,
                "a forbidden method",
            ));
        }
        let method = normalize_method(&method);
        // 5. "Let parsedURL be the result of encoding-parsing a URL url,
        // relative to this's relevant settings object." 6. "If parsedURL is
        // failure, then throw a "SyntaxError" DOMException."
        let text = usv_string(scope, args.get(1))?;
        let Some(mut url) = parse_url(scope, &text)? else {
            return Err(dom_error(
                scope,
                DomErrorName::SyntaxError,
                "not a valid URL",
            ));
        };
        url.fragment = None;
        // 7. "If the async argument is omitted, set async to true, and set
        // username and password to null."
        let sync = args.len() > 2 && !scope.to_boolean(args.get(2));
        // 9. "If async is false, the current global object is a Window
        // object, and either this's timeout is not 0 or this's response
        // type is not the empty string, then throw an "InvalidAccessError"
        // DOMException."
        let (timeout, response_type) =
            with_data::<XhrData, _>(scope, this, |x| (x.timeout, x.response_type.clone()))?;
        if sync && (timeout != 0 || !response_type.is_empty()) {
            return Err(dom_error(
                scope,
                DomErrorName::InvalidAccessError,
                "a synchronous request has no timeout or response type",
            ));
        }
        // 10. "Terminate this's fetch controller." 11. Set the request's
        // variables; "response to a network error", "received bytes to the
        // empty byte sequence", "response object to null".
        let url = dom::serialize(&url);
        let (was_opened, old) = with_data::<XhrData, _>(scope, this, |x| {
            let old = x.fetch.take();
            x.send = false;
            x.method = method;
            x.url = url;
            x.sync = sync;
            x.headers.clear();
            x.error = true;
            x.status = 0;
            x.content_type.clear();
            x.received.clear();
            x.response_object = None;
            let was = x.state == OPENED;
            x.state = OPENED;
            (was, old)
        })?;
        if let Some(id) = old {
            state(scope)?.api.in_flight.remove(&id);
        }
        // 12. "If this's state is not opened, then: 1. Set this's state to
        // opened. 2. Fire an event named readystatechange at this."
        if !was_opened {
            fire(scope, this, "readystatechange", None)?;
        }
        Ok(scope.undefined())
    })?;
    // XHR §3.5.2† `setRequestHeader(name, value)`: "1. If this's state is
    // not opened, then throw an "InvalidStateError" DOMException. 2. If
    // this's send() flag is set, then throw an "InvalidStateError"
    // DOMException. 3. Normalize value. 4. If name is not a header name or
    // value is not a header value, then throw a "SyntaxError" DOMException.
    // 5. If (name, value) is a forbidden request-header, then return. 6.
    // Combine (name, value) in this's author request headers." Step 5 is
    // the kernel's (module docs): it removes forbidden headers itself.
    scope.define_method(proto, "setRequestHeader", 2, |scope, args| {
        let this = args.this();
        let name = byte_string(scope, args.get(0))?;
        let value = normalize_value(&byte_string(scope, args.get(1))?);
        let (st, send) = with_data::<XhrData, _>(scope, this, |x| (x.state, x.send))?;
        if st != OPENED || send {
            return Err(dom_error(
                scope,
                DomErrorName::InvalidStateError,
                "not opened, or already sent",
            ));
        }
        if !is_token(&name) || !is_value(&value) {
            return Err(dom_error(
                scope,
                DomErrorName::SyntaxError,
                "not a valid header name or value",
            ));
        }
        with_data::<XhrData, _>(scope, this, |x| {
            combine_header(&mut x.headers, &name, &value)
        })?;
        Ok(scope.undefined())
    })?;
    // XHR §3.5.3† `timeout` (kept, not enforced: module docs).
    attribute_rw(
        scope,
        proto,
        "timeout",
        |scope, args| {
            let t = with_data::<XhrData, _>(scope, args.this(), |x| x.timeout)?;
            Ok(scope.number(f64::from(t)))
        },
        |scope, args| {
            let n = scope.to_number(args.get(0))?;
            let t = if n.is_finite() && n > 0.0 {
                n.min(f64::from(u32::MAX)) as u32
            } else {
                0
            };
            with_data::<XhrData, _>(scope, args.this(), |x| x.timeout = t)?;
            Ok(scope.undefined())
        },
    )?;
    // XHR §3.5.4† `withCredentials`: the setter "1. If this's state is not
    // unsent or opened, then throw an "InvalidStateError" DOMException. 2.
    // If this's send() flag is set, then throw an "InvalidStateError"
    // DOMException. 3. Set this's cross-origin credentials to the given
    // value." The kernel decides the credentials (module docs).
    attribute_rw(
        scope,
        proto,
        "withCredentials",
        |scope, args| {
            let w = with_data::<XhrData, _>(scope, args.this(), |x| x.with_credentials)?;
            Ok(scope.boolean(w))
        },
        |scope, args| {
            let v = scope.to_boolean(args.get(0));
            let (st, send) = with_data::<XhrData, _>(scope, args.this(), |x| (x.state, x.send))?;
            if st > OPENED || send {
                return Err(dom_error(
                    scope,
                    DomErrorName::InvalidStateError,
                    "already sent",
                ));
            }
            with_data::<XhrData, _>(scope, args.this(), |x| x.with_credentials = v)?;
            Ok(scope.undefined())
        },
    )?;
    // XHR §3.5.5† `upload`: "return this's upload object".
    attribute(scope, proto, "upload", |scope, args| {
        match with_data::<XhrData, _>(scope, args.this(), |x| x.upload.clone())? {
            Some(h) => scope.local(&h),
            None => Ok(scope.null()),
        }
    })?;
    scope.define_method(proto, "send", 0, |scope, args| {
        xhr_send(scope, args.this(), args.get(0))
    })?;
    // XHR §3.5.8† `abort()`: "1. Abort this's fetch controller. 2. If
    // this's state is opened with this's send() flag set, headers received,
    // or loading, then run the request error steps for this and abort. 3. If
    // this's state is done, then set this's state to unsent and this's
    // response to a network error. No readystatechange event is
    // dispatched."
    scope.define_method(proto, "abort", 0, |scope, args| {
        let this = args.this();
        let (st, send, id) =
            with_data::<XhrData, _>(scope, this, |x| (x.state, x.send, x.fetch.take()))?;
        if let Some(id) = id {
            state(scope)?.api.in_flight.remove(&id);
        }
        if (st == OPENED && send) || st == HEADERS_RECEIVED || st == LOADING {
            request_error(scope, this, "abort")?;
        }
        with_data::<XhrData, _>(scope, this, |x| {
            if x.state == DONE {
                x.state = UNSENT;
                x.error = true;
            }
        })?;
        Ok(scope.undefined())
    })
}

/// XHR §3.5.6† `send(body)`.
fn xhr_send<'s>(scope: &mut Scope<'s>, this: Local<'s>, body: Local<'s>) -> Result<Local<'s>> {
    // "1. If this's state is not opened, then throw an "InvalidStateError"
    // DOMException. 2. If this's send() flag is set, then throw an
    // "InvalidStateError" DOMException."
    let (st, send, sync, method, url, mut headers) = with_data::<XhrData, _>(scope, this, |x| {
        (
            x.state,
            x.send,
            x.sync,
            x.method.clone(),
            x.url.clone(),
            x.headers.clone(),
        )
    })?;
    if st != OPENED || send {
        return Err(dom_error(
            scope,
            DomErrorName::InvalidStateError,
            "not opened, or already sent",
        ));
    }
    if sync {
        return Err(dom_error(
            scope,
            DomErrorName::NetworkError,
            "synchronous XMLHttpRequest is not supported",
        ));
    }
    // "3. If this's request method is `GET` or `HEAD`, then set body to
    // null. 4. If body is not null, then: ... extract body; if this's author
    // request headers contains `Content-Type` ... ; otherwise ... set
    // (`Content-Type`, extractedContentType)."
    let body = if method == "GET" || method == "HEAD" {
        None
    } else {
        extract_body(scope, body)?
    };
    if let Some((_, Some(ty))) = &body
        && get_header(&headers, "content-type").is_none()
    {
        headers.push(("Content-Type".to_owned(), ty.clone()));
    }
    let Some(parsed) = dom::parse_url(&dom::cps(&url), None) else {
        return Err(dom_error(
            scope,
            DomErrorName::SyntaxError,
            "not a valid URL",
        ));
    };
    // "13. Set this's send() flag."
    with_data::<XhrData, _>(scope, this, |x| x.send = true)?;
    // "14. If this's synchronous flag is unset, then: 1. Fire a progress
    // event named loadstart at this with 0 and 0. ... 3. If this's state is
    // not opened or this's send() flag is unset, then return."
    fire(scope, this, "loadstart", Some((0, 0)))?;
    let (st, send) = with_data::<XhrData, _>(scope, this, |x| (x.state, x.send))?;
    if st != OPENED || !send {
        return Ok(scope.undefined());
    }
    // "4. ... Set this's fetch controller to the result of fetching req":
    // the request goes to the embedder; its events are [`xhr_event`].
    let handle = scope.persist(this);
    let prepared = Prepared {
        method,
        url: parsed,
        headers,
        body,
        mode: ApiMode::Cors,
    };
    match send_request(scope, prepared, Owner::Xhr(handle))? {
        Some(id) => {
            with_data::<XhrData, _>(scope, this, |x| x.fetch = Some(id))?;
        }
        // A request that cannot be made is a network error, as one the
        // network refuses is: its events come in a task.
        None => {
            request_error(scope, this, "error")?;
        }
    }
    Ok(scope.undefined())
}

/// XHR §3.6† the response members.
fn install_xhr_response(scope: &mut Scope<'_>, proto: Local<'_>) -> Result<()> {
    // `readyState`: "return this's state".
    attribute(scope, proto, "readyState", |scope, args| {
        let s = with_data::<XhrData, _>(scope, args.this(), |x| x.state)?;
        Ok(scope.number(f64::from(s)))
    })?;
    // `responseURL`: "the empty string if this's response's URL is null;
    // otherwise its serialization with the exclude fragment flag set".
    attribute(scope, proto, "responseURL", |scope, args| {
        let u = with_data::<XhrData, _>(scope, args.this(), |x| {
            if x.error {
                String::new()
            } else {
                x.url.clone()
            }
        })?;
        Ok(scope.string(&u))
    })?;
    // `status`: "return this's response's status" (0 for a network error).
    attribute(scope, proto, "status", |scope, args| {
        let s =
            with_data::<XhrData, _>(scope, args.this(), |x| if x.error { 0 } else { x.status })?;
        Ok(scope.number(f64::from(s)))
    })?;
    // `statusText`: "return this's response's status message" (module
    // docs: empty).
    attribute(scope, proto, "statusText", |scope, args| {
        with_data::<XhrData, _>(scope, args.this(), |_| ())?;
        Ok(scope.string(""))
    })?;
    // `getResponseHeader(name)`: "return the result of getting name from
    // this's response's header list" (the one header the kernel sends).
    scope.define_method(proto, "getResponseHeader", 1, |scope, args| {
        let name = byte_string(scope, args.get(0))?;
        let v = with_data::<XhrData, _>(scope, args.this(), |x| {
            (!x.error
                && x.state >= HEADERS_RECEIVED
                && same_name(&name, "content-type")
                && !x.content_type.is_empty())
            .then(|| String::from_utf8_lossy(&x.content_type).into_owned())
        })?;
        match v {
            Some(v) => Ok(scope.string(&v)),
            None => Ok(scope.null()),
        }
    })?;
    // `getAllResponseHeaders()`: each header "name: value" with CR LF,
    // names lowercased and sorted.
    scope.define_method(proto, "getAllResponseHeaders", 0, |scope, args| {
        let v = with_data::<XhrData, _>(scope, args.this(), |x| {
            if !x.error && x.state >= HEADERS_RECEIVED && !x.content_type.is_empty() {
                format!(
                    "content-type: {}\r\n",
                    String::from_utf8_lossy(&x.content_type)
                )
            } else {
                String::new()
            }
        })?;
        Ok(scope.string(&v))
    })?;
    // `overrideMimeType(mime)`: "1. If this's state is loading or done, then
    // throw an "InvalidStateError" DOMException. 2. Set this's override MIME
    // type to the result of parsing mime. 3. If ... failure, then set ...
    // to `application/octet-stream`."
    scope.define_method(proto, "overrideMimeType", 1, |scope, args| {
        let mime = byte_string(scope, args.get(0))?;
        let st = with_data::<XhrData, _>(scope, args.this(), |x| x.state)?;
        if st == LOADING || st == DONE {
            return Err(dom_error(
                scope,
                DomErrorName::InvalidStateError,
                "already loading",
            ));
        }
        let mime = if clazel_mime::mime_type::parse::parse_from_bytes(mime.as_bytes()).is_some() {
            mime
        } else {
            "application/octet-stream".to_owned()
        };
        with_data::<XhrData, _>(scope, args.this(), |x| x.override_mime = Some(mime))?;
        Ok(scope.undefined())
    })?;
    // `responseType`: the setter "... 2. If this's state is loading or
    // done, then throw an "InvalidStateError" DOMException. 3. If the
    // current global object is a Window object and this's synchronous flag
    // is set, then throw an "InvalidAccessError" DOMException. 4. Set this's
    // response type to the given value." An unknown value is ignored (an
    // enumeration attribute's setter).
    attribute_rw(
        scope,
        proto,
        "responseType",
        |scope, args| {
            let t = with_data::<XhrData, _>(scope, args.this(), |x| x.response_type.clone())?;
            Ok(scope.string(&t))
        },
        |scope, args| {
            let v = usv_string(scope, args.get(0))?;
            if !["", "arraybuffer", "blob", "document", "json", "text"].contains(&v.as_str()) {
                return Ok(scope.undefined());
            }
            let (st, sync) = with_data::<XhrData, _>(scope, args.this(), |x| (x.state, x.sync))?;
            if st == LOADING || st == DONE {
                return Err(dom_error(
                    scope,
                    DomErrorName::InvalidStateError,
                    "already loading",
                ));
            }
            if sync {
                return Err(dom_error(
                    scope,
                    DomErrorName::InvalidAccessError,
                    "a synchronous request",
                ));
            }
            with_data::<XhrData, _>(scope, args.this(), |x| x.response_type = v)?;
            Ok(scope.undefined())
        },
    )?;
    // `responseText`: "1. If this's response type is not the empty string or
    // "text", then throw an "InvalidStateError" DOMException. 2. If this's
    // state is not loading or done, then return the empty string. 3. Return
    // the result of getting a text response for this."
    attribute(scope, proto, "responseText", |scope, args| {
        let this = args.this();
        let (ty, st) =
            with_data::<XhrData, _>(scope, this, |x| (x.response_type.clone(), x.state))?;
        if !ty.is_empty() && ty != "text" {
            return Err(dom_error(
                scope,
                DomErrorName::InvalidStateError,
                "the response type is not text",
            ));
        }
        if st != LOADING && st != DONE {
            return Ok(scope.string(""));
        }
        text_response(scope, this)
    })?;
    // `response`: "1. If this's response type is the empty string or
    // "text", then: 1. If this's state is not loading or done, then return
    // the empty string. 2. Return the result of getting a text response for
    // this. 2. If this's state is not done, then return null. 3. If this's
    // response object is failure, then return null. 4. If this's response
    // object is non-null, then return it. 5. If this's response type is
    // "arraybuffer", then set this's response object to a new ArrayBuffer
    // object representing this's received bytes. ... 8. Otherwise: ...
    // "json": Let jsonObject be the result of running parse JSON from bytes
    // on this's received bytes. If that threw an exception, then return
    // null. Set this's response object to jsonObject. 9. Return this's
    // response object."
    attribute(scope, proto, "response", |scope, args| {
        let this = args.this();
        let (ty, st, cached, error) = with_data::<XhrData, _>(scope, this, |x| {
            (
                x.response_type.clone(),
                x.state,
                x.response_object.clone(),
                x.error,
            )
        })?;
        if ty.is_empty() || ty == "text" {
            if st != LOADING && st != DONE {
                return Ok(scope.string(""));
            }
            return text_response(scope, this);
        }
        if st != DONE || error {
            return Ok(scope.null());
        }
        match cached {
            Some(Some(h)) => return scope.local(&h),
            Some(None) => return Ok(scope.null()),
            None => {}
        }
        let bytes = with_data::<XhrData, _>(scope, this, |x| x.received.clone())?;
        let made = match ty.as_str() {
            "arraybuffer" => Some(scope.new_array_buffer(bytes)?),
            "json" => match parse_json(scope, &bytes) {
                Ok(v) => Some(v),
                Err(Error::Thrown(_)) => None,
                Err(e) => return Err(e),
            },
            // "blob" and "document" (module docs).
            _ => None,
        };
        let handle = made.map(|v| scope.persist(v));
        with_data::<XhrData, _>(scope, this, |x| x.response_object = Some(handle.clone()))?;
        match made {
            Some(v) => Ok(v),
            None => Ok(scope.null()),
        }
    })?;
    // `responseXML`: "1. If this's response type is not the empty string or
    // "document", then throw an "InvalidStateError" DOMException." Then null
    // (module docs).
    attribute(scope, proto, "responseXML", |scope, args| {
        let ty = with_data::<XhrData, _>(scope, args.this(), |x| x.response_type.clone())?;
        if !ty.is_empty() && ty != "document" {
            return Err(dom_error(
                scope,
                DomErrorName::InvalidStateError,
                "the response type is not document",
            ));
        }
        Ok(scope.null())
    })
}

/// XHR §3.6† "text response": "1. If xhr's response's body is null, then
/// return the empty string. 2. Let charset be the result of get a final
/// encoding for xhr. ... 4. If charset is null, then set charset to UTF-8.
/// 5. Return the result of running decode on xhr's received bytes using
/// charset." The final encoding is the `charset` parameter of the final
/// MIME type (the override, else the response's `Content-Type`).
fn text_response<'s>(scope: &mut Scope<'s>, this: Local<'s>) -> Result<Local<'s>> {
    let (bytes, content_type) = with_data::<XhrData, _>(scope, this, |x| {
        let ty = match &x.override_mime {
            Some(m) => m.as_bytes().to_vec(),
            None => x.content_type.clone(),
        };
        (x.received.clone(), ty)
    })?;
    let points = super::encodings::decode_script(
        &bytes,
        &content_type,
        clazel_encoding::labels::spec::Encoding::Utf8,
    )
    .unwrap_or_default();
    let units = page::points_to_units(&points);
    Ok(scope.string_utf16(&units))
}

/// Fires an event named `ty` at the `XMLHttpRequest` `xhr` (DOM §2.10†
/// "fire an event"; XHR's "fire a progress event" with `progress`'s
/// transmitted and length): each listener of that type, in the order they
/// were added, is called with `xhr` as `this` (an object's `handleEvent`
/// with the object); what one throws is reported, and the microtask
/// checkpoint runs after each.
fn fire(
    scope: &mut Scope<'_>,
    xhr: Local<'_>,
    ty: &str,
    progress: Option<(u64, u64)>,
) -> Result<()> {
    let proto = shared(scope, |s| s.event_proto.clone())?;
    let proto = scope.local(&proto)?;
    let event = scope.new_object()?;
    scope.set_prototype_of(event, proto)?;
    let t = scope.string(ty);
    scope.set(event, Key::from("type"), t)?;
    scope.set(event, Key::from("target"), xhr)?;
    scope.set(event, Key::from("currentTarget"), xhr)?;
    scope.set(event, Key::from("srcElement"), xhr)?;
    let two = scope.number(2.0);
    scope.set(event, Key::from("eventPhase"), two)?;
    for (name, value) in [
        ("bubbles", false),
        ("cancelable", false),
        ("defaultPrevented", false),
        ("composed", false),
        ("isTrusted", true),
    ] {
        let v = scope.boolean(value);
        scope.set(event, Key::from(name), v)?;
    }
    let now = page::page(scope)?.hooks.now_ms();
    let stamp = scope.number(now);
    scope.set(event, Key::from("timeStamp"), stamp)?;
    if let Some((loaded, total)) = progress {
        let computable = scope.boolean(total != 0);
        scope.set(event, Key::from("lengthComputable"), computable)?;
        let l = scope.number(loaded as f64);
        scope.set(event, Key::from("loaded"), l)?;
        let t = scope.number(total as f64);
        scope.set(event, Key::from("total"), t)?;
    }
    let listeners = with_data::<XhrData, _>(scope, xhr, |x| {
        x.listeners
            .iter()
            .filter(|l| l.ty == ty)
            .cloned()
            .collect::<Vec<_>>()
    })?;
    for l in listeners {
        let callback = scope.local(&l.callback)?;
        if l.once {
            remove_listener(scope, xhr, &l.ty, callback)?;
        }
        state(scope)?.running = state(scope)?.running.saturating_add(1);
        let called = if scope.is_callable(callback) {
            scope.call(callback, xhr, &[event]).map(|_| ())
        } else if l.handler {
            Ok(())
        } else {
            // DOM §2.10† "inner invoke": "If listener's callback is an
            // object with a handleEvent method, call it."
            match scope.get(callback, Key::from("handleEvent")) {
                Ok(f) if scope.is_callable(f) => scope.call(f, callback, &[event]).map(|_| ()),
                Ok(_) => Err(type_error(scope, "the listener has no handleEvent method")),
                Err(e) => Err(e),
            }
        };
        let st = state(scope)?;
        st.running = st.running.saturating_sub(1);
        match called {
            Ok(()) => {}
            Err(e @ (Error::Terminated | Error::OutOfMemory)) => return Err(e),
            Err(e) => report(scope, "", e)?,
        }
        super::element::clean_up_after_running_script(scope)?;
    }
    Ok(())
}

/// XHR §3.5.6† "request error steps" (xhr, event): "1. Set xhr's state to
/// done. 2. Unset xhr's send() flag. 3. Set xhr's response to a network
/// error. 4. If xhr's synchronous flag is set, then throw exception. 5. Fire
/// an event named readystatechange at xhr. 6. If xhr's upload complete flag
/// is unset, then: ... (the upload object never fires: module docs) 7. Fire
/// a progress event named event at xhr with 0 and 0. 8. Fire a progress
/// event named loadend at xhr with 0 and 0."
fn request_error(scope: &mut Scope<'_>, xhr: Local<'_>, event: &str) -> Result<()> {
    with_data::<XhrData, _>(scope, xhr, |x| {
        x.state = DONE;
        x.send = false;
        x.error = true;
        x.fetch = None;
    })?;
    fire(scope, xhr, "readystatechange", None)?;
    fire(scope, xhr, event, Some((0, 0)))?;
    fire(scope, xhr, "loadend", Some((0, 0)))
}

/// A network event for an `XMLHttpRequest` (XHR §3.5.6† `send()` step
/// 14's processResponse, processBodyChunk, processEndOfBody and the
/// network error).
fn xhr_event(scope: &mut Scope<'_>, id: u64, xhr: &Handle, event: ApiEvent) -> Result<()> {
    let xhr = scope.local(xhr)?;
    // A request that `open()` or `abort()` replaced is not this one.
    if with_data::<XhrData, _>(scope, xhr, |x| x.fetch)? != Some(id) {
        state(scope)?.api.in_flight.remove(&id);
        return Ok(());
    }
    match event {
        // processResponse: "1. Set this's response to response. 2. Handle
        // errors for this. ... 4. Set this's state to headers received. 5.
        // Fire an event named readystatechange at this."
        ApiEvent::Response {
            status,
            content_type,
        } => {
            if let Some(entry) = state(scope)?.api.in_flight.get_mut(&id) {
                entry.responded = true;
            }
            with_data::<XhrData, _>(scope, xhr, |x| {
                x.error = false;
                x.status = status;
                x.content_type = content_type;
                x.state = HEADERS_RECEIVED;
            })?;
            fire(scope, xhr, "readystatechange", None)
        }
        // processBodyChunk: "1. Append bytes to this's received bytes. ...
        // 4. If this's state is headers received, then set this's state to
        // loading. 5. Fire an event named readystatechange at this. 6. Fire a
        // progress event named progress at this with this's received bytes's
        // length and length."
        ApiEvent::Body(bytes) => {
            let loaded = with_data::<XhrData, _>(scope, xhr, |x| {
                x.received.extend_from_slice(&bytes);
                if x.state == HEADERS_RECEIVED {
                    x.state = LOADING;
                }
                x.received.len() as u64
            })?;
            fire(scope, xhr, "readystatechange", None)?;
            fire(scope, xhr, "progress", Some((loaded, 0)))
        }
        // "handle response end-of-body": "1. Handle errors for xhr. 2. If
        // xhr's response is a network error, then return. 3. Let transmitted
        // be xhr's received bytes's length. ... 5. If xhr's synchronous flag
        // is unset, then fire a progress event named progress at xhr with
        // transmitted and length. 6. Set xhr's state to done. 7. Unset xhr's
        // send() flag. 8. Fire an event named readystatechange at xhr. 9.
        // Fire a progress event named load at xhr with transmitted and
        // length. 10. Fire a progress event named loadend at xhr with
        // transmitted and length."
        ApiEvent::End => {
            let responded = state(scope)?
                .api
                .in_flight
                .remove(&id)
                .is_some_and(|e| e.responded);
            if !responded {
                return request_error(scope, xhr, "error");
            }
            let n = with_data::<XhrData, _>(scope, xhr, |x| x.received.len() as u64)?;
            fire(scope, xhr, "progress", Some((n, n)))?;
            with_data::<XhrData, _>(scope, xhr, |x| {
                x.state = DONE;
                x.send = false;
                x.fetch = None;
            })?;
            fire(scope, xhr, "readystatechange", None)?;
            fire(scope, xhr, "load", Some((n, n)))?;
            fire(scope, xhr, "loadend", Some((n, n)))
        }
        // "handle errors": "If xhr's response is a network error, then run
        // the request error steps for xhr, error, and a "NetworkError"
        // DOMException."
        ApiEvent::Failed => {
            state(scope)?.api.in_flight.remove(&id);
            request_error(scope, xhr, "error")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        combine_header, get_header, is_token, normalize_method, normalize_value, sort_and_combine,
    };

    fn list(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(n, v)| ((*n).to_owned(), (*v).to_owned()))
            .collect()
    }

    #[test]
    fn header_lists() {
        let l = list(&[("B", "1"), ("a", "2"), ("b", "3")]);
        assert_eq!(get_header(&l, "b").as_deref(), Some("1, 3"));
        assert_eq!(get_header(&l, "c"), None);
        assert_eq!(sort_and_combine(&l), list(&[("a", "2"), ("b", "1, 3")]));
        let mut m = list(&[("X-A", "1")]);
        combine_header(&mut m, "x-a", "2");
        combine_header(&mut m, "y", "3");
        assert_eq!(m, list(&[("X-A", "1, 2"), ("y", "3")]));
        assert_eq!(normalize_value(" \t v w \r\n"), "v w");
        assert!(is_token("Content-Type") && !is_token("a b") && !is_token(""));
        assert_eq!(normalize_method("post"), "POST");
        assert_eq!(normalize_method("patch"), "patch");
    }
}
