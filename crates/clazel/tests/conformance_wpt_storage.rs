//! WPT's `cookies/` and `webstorage/` as pages (phase-7.md item 7.17 and exit
//! criterion 2): each test page is served by an in-process server, fetched by
//! the proven kernel (`step_real`, through the host), parsed and run by a real
//! sandboxed `clazel-renderer` in its graphical mode, and its scripts' cookie
//! and storage calls are the renderer's Phase 2 messages to the kernel, which
//! holds the jar and the storage. Nothing here talks to the engine directly.
//!
//! The files are the copies in `crates/clazel-web/tests/data/wpt-web/` (WPT
//! commit 10dd48f8bc0c18d6b695c83dfa230880385dbf79, `SOURCE.md` there). The
//! runner supplies the two files WPT lets each browser supply
//! (`tests/support/`): `testharnessreport.js`, which ends the page by
//! navigating it to `/clazel-report?RESULTS`, so the results come back the
//! only way a page's data leaves it, through the kernel's `Navigate` and
//! fetch; and `testdriver-vendor.js`, whose one method is
//! `delete_all_cookies`. A `.window.js` or window-global `.any.js` test is
//! served as WPT's server serves it, in a page that loads the harness and its
//! `// META: script=` files (`NAME.window.html`, `NAME.any.html`).
//!
//! Which pages run: every `.html`, `.window.js` and `.any.js` test of the two
//! directories but those WPT's server would have to change (`.sub.`, `.py`
//! handlers), manual tests (`-manual`), helpers (`resources/`) and `https:`
//! ones (`.https.`), which need a TLS server with WPT's certificates. Each page
//! runs in its own host (a fresh kernel, so an empty jar and empty storage),
//! at `http://web-platform.test/`, for at most 30 s (testharness.js's own
//! timeout is 10 s), or 70 s for a page marked `<meta name=timeout
//! content=long>` or `// META: timeout=long` (testharness.js's is then 60 s);
//! eight pages run at a time.
//!
//! A page passes when its harness completes `OK` with every subtest passing.
//! Every page that does not pass is in [`KNOWN`] with the reason, and a page
//! listed there that passes fails the run, so the list is exact. The run prints
//! one `clazel-conformance:` line.
//!
//! The kernel's own conformance tests over the same suites, converted to
//! tables (`clazel-kernel`'s `conformance_wpt_cookies` and
//! `conformance_wpt_webstorage`, and `tests/conformance_wpt_cookies.rs` here),
//! are the evidence for its proofs and stay as they are.
#![cfg(unix)]

mod support;

#[path = "support/server.rs"]
mod server;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use clazel::Host;
use clazel_kernel::exec::records::EventRecord;
use server::{Reply, Request, serve};

/// Where every page is.
const ORIGIN: &str = "http://web-platform.test";

/// The directories run.
const DIRS: [&str; 2] = ["cookies", "webstorage"];

/// The page's subtests are `httpCookieTest`s or `httpRedirectCookieTest`s
/// (`/cookies/resources/cookie-test.js`). Each first reads and expires the
/// cookies through an iframe of `echo-cookie.html` (or of the redirect
/// target, answered by `postMessage`), whose `load` never fires because the
/// renderer loads no frames, so its first `await` never settles and the
/// harness times out; it would then set the cookie with `fetch()` of WPT's
/// `cookie.py` handler, which this runner does not serve.
/// The `promise_test`s run one at a time, so every subtest after the first
/// of these is not run. (`name-ctl.html` and `value-ctl.html` begin with 33
/// `domCookieTest`s through `document.cookie`, which pass.)
const HTTP: &str = "httpCookieTest needs an iframe of echo-cookie.html (never loads: no frames), \
     fetch() and WPT's cookie.py; its first await never settles, so the harness times out";
/// The page calls testdriver.js's `get_all_cookies` or `get_named_cookie`,
/// WebDriver commands this runner's `testdriver-vendor.js` does not
/// implement: a page cannot read a cookie's `SameSite` itself.
const DRIVER: &str = "test_driver.get_all_cookies/get_named_cookie (WebDriver) are not implemented by the runner's testdriver-vendor.js";
/// `eventTestHarness.js` runs each test for `sessionStorage` first, which is
/// not modelled, then for `localStorage`, which waits for an iframe's `load`
/// the renderer never fires.
const EVENTS: &str = "eventTestHarness.js: sessionStorage is not modelled, and the localStorage half needs an iframe (the renderer loads no frames)";
/// The page uses `fetch()` to set or read cookies through HTTP, from WPT's
/// Python handlers (`cookies/resources/cookie.py` and the others, some
/// reached through `cookie-helper.sub.js`). `fetch()` reaches the kernel now
/// (item 7.16), but this runner serves no `.py` handler and rewrites no
/// `.sub.` file, so every such request is a 404 and the subtests fail.
const FETCH: &str = "fetch()es WPT's Python cookie handlers (cookies/resources/*.py), which this runner does not serve";
/// The page uses an `iframe` (its document, its window, or storage events
/// fired at it): the renderer runs one document and loads no frames.
const FRAME: &str = "needs an iframe's document or window (the renderer loads no frames)";
/// The page loads `.sub.js` helpers from `/common/` that WPT's server
/// rewrites; they are not vendored, and this runner rewrites nothing.
const SUB: &str =
    "needs WPT's server substitutions (/common/get-host-info.sub.js, cookie-helper.sub.js)";
/// `window.open` is not implemented.
const OPEN: &str = "needs window.open, which is not implemented";
/// `sessionStorage` is not modelled: the kernel keeps `localStorage` only
/// (Phase 2's storage messages); every `localStorage` subtest of the page
/// passes.
const SESSION: &str = "sessionStorage is not modelled (the kernel keeps localStorage only)";
/// `localStorage` is a plain object with the five methods and `length`: no
/// named or indexed properties (`localStorage.x`, `localStorage[9]`, `in`,
/// `delete`, `Object.getOwnPropertyNames`), which need WebIDL's legacy
/// platform objects (#310), and no `Storage` interface object; and
/// `sessionStorage` is not modelled.
const NAMED: &str = "Storage's named and indexed properties and the Storage interface (legacy platform objects, #310); no sessionStorage";
/// `StorageEvent` is not an interface the bindings expose.
const EVENT: &str = "StorageEvent is not exposed";
/// `localStorage`'s methods are plain functions, not WebIDL operations, so
/// a missing argument is `undefined` converted to a string, not a `TypeError`.
const ARGS: &str =
    "Storage's methods are not WebIDL operations: a missing argument does not throw TypeError";
/// `key(n)` converts `n` with ToNumber, not WebIDL's `unsigned long`
/// (modulo 2^32), and `sessionStorage` is not modelled.
const KEY: &str =
    "key() does not convert its index as WebIDL's unsigned long (modulo 2^32); no sessionStorage";
/// A full storage throws an `Error` named in its message, not a
/// `QuotaExceededError` `DOMException`.
const QUOTA: &str = "a full storage throws an Error, not a QuotaExceededError DOMException";

/// The pages that do not pass, and why. Each reason is what the page's
/// failures say (run with `CLAZEL_WPT_ONLY=PATH` and `--nocapture`).
const KNOWN: &[(&str, &str)] = &[
    ("cookies/attributes/expires.html", HTTP),
    ("cookies/attributes/invalid.html", HTTP),
    ("cookies/attributes/max-age.html", HTTP),
    ("cookies/attributes/path-redirect.html", HTTP),
    ("cookies/attributes/path.html", HTTP),
    ("cookies/attributes/secure-non-secure.html", OPEN),
    ("cookies/cookie-enabled-noncookie-frame.html", FRAME),
    ("cookies/encoding/charset.html", HTTP),
    ("cookies/name/name-ctl.html", HTTP),
    ("cookies/name/name.html", HTTP),
    ("cookies/navigated-away.html", FRAME),
    ("cookies/origin-bound-cookies/port-bound-cookies.html", SUB),
    ("cookies/path/default.html", FRAME),
    ("cookies/path/match.html", FRAME),
    ("cookies/prefix/__host.document-cookie.html", FETCH),
    ("cookies/prefix/__host.header.html", FETCH),
    ("cookies/prefix/__secure.document-cookie.html", FETCH),
    ("cookies/prefix/__secure.header.html", FETCH),
    ("cookies/prefix/document-cookie.non-secure.html", FETCH),
    (
        "cookies/samesite/get_all_cookies-default-samesite.html",
        DRIVER,
    ),
    (
        "cookies/samesite/get_named_cookie-default-samesite.html",
        DRIVER,
    ),
    (
        "cookies/schemeful-same-site/schemeful-iframe-subresource.tentative.html",
        FRAME,
    ),
    (
        "cookies/schemeful-same-site/schemeful-navigation.tentative.html",
        SUB,
    ),
    (
        "cookies/schemeful-same-site/schemeful-subresource.tentative.html",
        SUB,
    ),
    ("cookies/size/name-and-value.html", HTTP),
    ("cookies/value/value-ctl.html", HTTP),
    ("cookies/value/value.html", HTTP),
    ("webstorage/defineProperty.window.js", NAMED),
    ("webstorage/document-domain.html", FRAME),
    ("webstorage/event_basic.html", EVENTS),
    ("webstorage/event_body_attribute.html", EVENTS),
    ("webstorage/event_case_sensitive.html", EVENTS),
    ("webstorage/event_constructor.window.js", EVENT),
    ("webstorage/event_initstorageevent.window.js", EVENT),
    ("webstorage/event_local_key.html", FRAME),
    ("webstorage/event_local_newvalue.html", FRAME),
    ("webstorage/event_local_oldvalue.html", FRAME),
    ("webstorage/event_local_removeitem.html", FRAME),
    ("webstorage/event_local_storagearea.html", FRAME),
    ("webstorage/event_local_url.html", FRAME),
    ("webstorage/event_local_window_open_oldvalue.html", OPEN),
    ("webstorage/event_no_duplicates.html", FRAME),
    ("webstorage/event_session_key.html", SESSION),
    ("webstorage/event_session_newvalue.html", SESSION),
    ("webstorage/event_session_oldvalue.html", SESSION),
    ("webstorage/event_session_removeitem.html", SESSION),
    ("webstorage/event_session_storagearea.html", SESSION),
    ("webstorage/event_session_url.html", SESSION),
    ("webstorage/event_session_window_open_scope.html", SESSION),
    ("webstorage/event_setattribute.html", EVENTS),
    (
        "webstorage/localstorage-about-blank-3P-iframe-opens-3P-window.partitioned.html",
        SUB,
    ),
    (
        "webstorage/localstorage-share-data-unrelated-origins.html",
        SUB,
    ),
    ("webstorage/missing_arguments.window.js", ARGS),
    ("webstorage/set.window.js", NAMED),
    ("webstorage/storage_builtins.window.js", NAMED),
    ("webstorage/storage_clear.window.js", NAMED),
    ("webstorage/storage_enumerate.window.js", NAMED),
    (
        "webstorage/storage_functions_not_overwritten.window.js",
        SESSION,
    ),
    ("webstorage/storage_getitem.window.js", NAMED),
    ("webstorage/storage_in.window.js", NAMED),
    ("webstorage/storage_indexing.window.js", NAMED),
    ("webstorage/storage_key.window.js", KEY),
    ("webstorage/storage_key_empty_string.window.js", SESSION),
    ("webstorage/storage_length.window.js", NAMED),
    (
        "webstorage/storage_local_quota_independent_from_session.window.js",
        SESSION,
    ),
    (
        "webstorage/storage_local_setitem_quotaexceedederr.window.js",
        QUOTA,
    ),
    ("webstorage/storage_local_window_open.window.js", OPEN),
    ("webstorage/storage_removeitem.window.js", NAMED),
    (
        "webstorage/storage_session_quota_independent_from_local.window.js",
        SESSION,
    ),
    (
        "webstorage/storage_session_setitem_quotaexceedederr.window.js",
        SESSION,
    ),
    (
        "webstorage/storage_session_window_noopener.window.js",
        SESSION,
    ),
    ("webstorage/storage_session_window_open.window.js", SESSION),
    ("webstorage/storage_session_window_reopen.window.js", OPEN),
    ("webstorage/storage_set_value_enumerate.window.js", SESSION),
    ("webstorage/storage_setitem.window.js", NAMED),
    ("webstorage/storage_string_conversion.window.js", NAMED),
    (
        "webstorage/storage_supported_property_names.window.js",
        NAMED,
    ),
    ("webstorage/symbol-props.window.js", NAMED),
];

/// The runner's own files, served at WPT's paths.
const REPORT: &str = include_str!("support/testharnessreport.js");
const VENDOR: &str = include_str!("support/testdriver-vendor.js");

/// A stand-in GPU process: it reads the list socket it is given and throws the
/// lists away, so the renderer runs in its graphical mode (the one that runs
/// scripts) with nothing drawn.
const GPU: &str = r#"
my $fd;
for my $i (0 .. $#ARGV - 1) { $fd = $ARGV[$i + 1] if $ARGV[$i] eq '--list-fd'; }
open(my $list, '<&=', $fd) or die "list: $!";
binmode $list;
my $buf;
while (sysread($list, $buf, 65536)) {}
"#;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../clazel-web/tests/data/wpt-web")
}

/// Every test page under `dir` (module docs), as paths relative to the root.
fn pages() -> Vec<String> {
    fn walk(dir: &Path, rel: &str, out: &mut Vec<String>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for e in entries.flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            let r = format!("{rel}/{name}");
            if e.path().is_dir() {
                walk(&e.path(), &r, out);
            } else if is_test(&r) {
                out.push(r);
            }
        }
    }
    let mut out = Vec::new();
    for d in DIRS {
        walk(&root().join(d), d, &mut out);
    }
    out.sort();
    out
}

fn is_test(rel: &str) -> bool {
    let name = rel.rsplit('/').next().unwrap_or(rel);
    if rel.contains("/resources/")
        || name.contains(".sub.")
        || name.contains(".https.")
        || name.contains("-manual")
    {
        return false;
    }
    if name.ends_with(".html") || name.ends_with(".htm") || name.ends_with(".window.js") {
        return true;
    }
    if name.ends_with(".any.js") {
        let text = std::fs::read_to_string(root().join(rel)).unwrap_or_default();
        return match meta(&text, "global").first() {
            None => true,
            Some(g) => g.split(',').any(|g| g.trim() == "window"),
        };
    }
    false
}

/// The values of `// META: key=value` lines.
fn meta(text: &str, key: &str) -> Vec<String> {
    let prefix = format!("// META: {key}=");
    text.lines()
        .filter_map(|l| l.trim().strip_prefix(prefix.as_str()))
        .map(|v| v.trim().to_owned())
        .collect()
}

/// The URL path a test page is served at.
fn page_path(rel: &str) -> String {
    match rel.strip_suffix(".js") {
        Some(base) => format!("/{base}.html"),
        None => format!("/{rel}"),
    }
}

/// The page WPT's server makes for a `.window.js` or `.any.js` test.
fn wrapper(rel: &str, text: &str) -> String {
    let name = rel.rsplit('/').next().unwrap_or(rel);
    let mut html = String::from(
        "<!DOCTYPE html>\n\
         <script src=/resources/testharness.js></script>\n\
         <script src=/resources/testharnessreport.js></script>\n",
    );
    // WPT's server writes `// META: timeout=long` as the meta element
    // testharness.js reads.
    if meta(text, "timeout").iter().any(|t| t == "long") {
        html.push_str("<meta name=timeout content=long>\n");
    }
    for s in meta(text, "script") {
        let _ = writeln!(html, "<script src=\"{s}\"></script>");
    }
    let _ = write!(
        html,
        "<div id=log></div>\n<script src=\"{name}\"></script>\n"
    );
    html
}

fn reply(status: &str, content_type: &str, body: Vec<u8>) -> Reply {
    Reply {
        head: format!("HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\n"),
        piece: body,
        times: 1,
    }
}

/// Whether testharness.js gives the page its long timeout (60 s, not 10 s):
/// the page has `<meta name="timeout" content="long">`, or is a `.js` test
/// with `// META: timeout=long`.
fn is_long(rel: &str) -> bool {
    let text = std::fs::read_to_string(root().join(rel)).unwrap_or_default();
    if rel.ends_with(".js") {
        return meta(&text, "timeout").iter().any(|t| t == "long");
    }
    let flat: String = text
        .chars()
        .filter(|c| !matches!(c, '"' | '\''))
        .collect::<String>()
        .to_ascii_lowercase();
    flat.contains("name=timeout content=long")
}

/// What the server answers for `path`.
fn route(path: &str) -> Reply {
    let path = path.split(['?', '#']).next().unwrap_or(path);
    match path {
        "/clazel-report" => return reply("200 OK", "text/plain", b"done".to_vec()),
        "/resources/testharnessreport.js" => {
            return reply("200 OK", "text/javascript", REPORT.as_bytes().to_vec());
        }
        "/resources/testdriver-vendor.js" => {
            return reply("200 OK", "text/javascript", VENDOR.as_bytes().to_vec());
        }
        _ => {}
    }
    let rel = path.trim_start_matches('/');
    let not_found = || reply("404 Not Found", "text/plain", Vec::new());
    if rel.contains("..") || rel.ends_with(".py") {
        return not_found();
    }
    for suffix in [".window.html", ".any.html"] {
        if let Some(base) = rel.strip_suffix(suffix) {
            let js = format!("{base}{}", suffix.replace(".html", ".js"));
            return match std::fs::read_to_string(root().join(&js)) {
                Ok(text) => reply("200 OK", "text/html", wrapper(&js, &text).into_bytes()),
                Err(_) => not_found(),
            };
        }
    }
    let Ok(body) = std::fs::read(root().join(rel)) else {
        return not_found();
    };
    let content_type = match rel.rsplit('.').next().unwrap_or("") {
        "js" => "text/javascript",
        "css" => "text/css",
        "json" => "application/json",
        "html" | "htm" => "text/html",
        _ => "text/plain",
    };
    reply("200 OK", content_type, body)
}

/// What a page gave.
#[derive(Debug, Default)]
struct Outcome {
    pass: usize,
    fail: usize,
    harness: String,
    details: Vec<String>,
}

impl Outcome {
    fn passed(&self) -> bool {
        self.harness == "OK" && self.fail == 0
    }
}

/// `%XX` escapes decoded, as UTF-8 (lossy).
fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        let hex = bytes
            .get(i.saturating_add(1)..i.saturating_add(3))
            .and_then(|h| std::str::from_utf8(h).ok())
            .and_then(|h| u8::from_str_radix(h, 16).ok());
        match (b, hex) {
            (b'%', Some(v)) => {
                out.push(v);
                i = i.saturating_add(3);
            }
            _ => {
                out.push(b);
                i = i.saturating_add(1);
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn outcome_of(results: &str) -> Outcome {
    let mut o = Outcome {
        harness: "NONE".to_owned(),
        ..Outcome::default()
    };
    for line in results.lines() {
        let mut parts = line.splitn(3, '\t');
        let (kind, status, rest) = (
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
        );
        match (kind, status) {
            ("count", p) => {
                o.pass = p.parse().unwrap_or(0);
                o.fail = rest.parse().unwrap_or(usize::MAX);
            }
            ("test", "0") => {}
            ("test", s) => {
                let what = match s {
                    "1" => "FAIL",
                    "2" => "TIMEOUT",
                    "3" => "NOTRUN",
                    _ => "PRECONDITION_FAILED",
                };
                o.details.push(format!("  {what} {rest}"));
            }
            ("harness", s) => {
                o.harness = match s {
                    "0" => "OK",
                    "1" => "ERROR",
                    "2" => "TIMEOUT",
                    "3" => "PRECONDITION_FAILED",
                    _ => "NONE",
                }
                .to_owned();
                if s != "0" {
                    o.details.push(format!("  harness: {rest}"));
                }
            }
            _ => {}
        }
    }
    o
}

/// Run one page through a host of its own.
fn run_page(rel: &str, renderer: &Path, gpu: &Path) -> Outcome {
    let server = serve(|r: &Request| route(&r.path));
    let renderer = renderer.to_path_buf();
    let gpu = gpu.to_path_buf();
    let mut host = Host::new(move |_| Command::new(&renderer)).with_gpu(move |_| {
        let mut c = Command::new("/usr/bin/perl");
        c.arg(&gpu);
        c
    });
    host.route = Some(server.addr);
    let tab = host.open(&format!("{ORIGIN}{}", page_path(rel)));
    host.event(EventRecord::Resize {
        tab,
        width: 800,
        height: 600,
        scale: 1,
    });
    let budget = if is_long(rel) { 70 } else { 30 };
    let end = Instant::now()
        .checked_add(Duration::from_secs(budget))
        .unwrap_or_else(Instant::now);
    let report = loop {
        let done = server.seen.lock().ok().and_then(|l| {
            l.iter()
                .find_map(|r| r.path.strip_prefix("/clazel-report?").map(percent_decode))
        });
        if let Some(r) = done {
            break Some(r);
        }
        if Instant::now() >= end || host.live() == 0 && host.state.renderers.is_empty() {
            break None;
        }
        host.pump(Duration::from_millis(20));
    };
    match report {
        Some(r) => outcome_of(&r),
        None => {
            let mut o = Outcome {
                harness: "NONE".to_owned(),
                ..Outcome::default()
            };
            o.details
                .push("  no report: the page never completed".to_owned());
            for l in host.log.iter().rev().take(8).rev() {
                o.details.push(format!("  host: {l}"));
            }
            o
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "starts sandboxed renderer processes")]
fn wpt_cookies_and_webstorage_through_the_kernel() {
    let only = std::env::var("CLAZEL_WPT_ONLY").unwrap_or_default();
    let renderer = support::binary("clazel-renderer");
    let gpu = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("wpt-storage-gpu.pl");
    assert!(
        std::fs::write(&gpu, GPU).is_ok(),
        "cannot write the GPU stand-in"
    );
    let pages: Vec<String> = pages()
        .into_iter()
        .filter(|p| p.contains(only.as_str()))
        .collect();
    // Eight pages at a time, each with its own host and server.
    let queue = Arc::new(Mutex::new(pages.clone()));
    let results = Arc::new(Mutex::new(BTreeMap::<String, Outcome>::new()));
    let workers: Vec<_> = (0..8)
        .map(|_| {
            let (queue, results) = (Arc::clone(&queue), Arc::clone(&results));
            let (renderer, gpu) = (renderer.clone(), gpu.clone());
            std::thread::spawn(move || {
                loop {
                    let next = queue.lock().ok().and_then(|mut q| q.pop());
                    let Some(rel) = next else { return };
                    let o = run_page(&rel, &renderer, &gpu);
                    if let Ok(mut r) = results.lock() {
                        r.insert(rel, o);
                    }
                }
            })
        })
        .collect();
    for w in workers {
        assert!(w.join().is_ok(), "a worker panicked");
    }
    let results = std::mem::take(&mut *results.lock().unwrap_or_else(|e| e.into_inner()));
    let (mut pass, mut subtests, mut problems) = (0usize, 0usize, Vec::new());
    for (rel, o) in &results {
        subtests = subtests.saturating_add(o.pass);
        let known = KNOWN.iter().any(|(k, _)| k == rel);
        if o.passed() {
            pass = pass.saturating_add(1);
            if known {
                problems.push(format!("{rel} passes but is listed in KNOWN"));
            }
        } else {
            println!("NOT A PASS {} {} {} {rel}", o.pass, o.fail, o.harness);
            for d in o.details.iter().take(15) {
                println!("{d}");
            }
            if !known {
                problems.push(format!("{rel} is not a pass and has no reason in KNOWN"));
            }
        }
    }
    for (k, why) in KNOWN {
        println!("  expected failure {k}: {why}");
    }
    let total = results.len();
    println!("  subtests passed: {subtests}");
    println!(
        "clazel-conformance: suite=\"WPT cookies/ and webstorage/ (testharness.js, through the kernel)\" pass={pass} xfail={} fail={} total={total}",
        total.saturating_sub(pass),
        problems.len()
    );
    if !only.is_empty() {
        return;
    }
    for (k, _) in KNOWN {
        if !results.contains_key(*k) {
            problems.push(format!(
                "{k} is in KNOWN but is not a page this runner runs"
            ));
        }
    }
    assert!(problems.is_empty(), "{problems:#?}");
}
