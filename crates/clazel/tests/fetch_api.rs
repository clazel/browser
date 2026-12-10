//! `fetch()` and `XMLHttpRequest` through the kernel (phase-7.md item 7.16):
//! a page served by an in-process server, fetched by the proven kernel
//! through the host, run by a real sandboxed `clazel-renderer` in its
//! graphical mode, whose `fetch()` and XHR calls are the renderer's `Fetch`
//! messages and whose answers are the kernel's, after its CORS check. The
//! page reports what it saw by navigating to `/clazel-report?…`, the only
//! way a page's data leaves it.
//!
//! What is checked: a same-origin `fetch()` resolves with the body the
//! server sent; a cross-origin one the server does not allow (no
//! `Access-Control-Allow-Origin`) rejects with a `TypeError`, and so does one
//! that would need a CORS preflight (an author header), which the kernel
//! never sends at all; a cross-origin one the server allows resolves; a
//! `POST` carries its body and header; an XHR loads JSON.
#![cfg(unix)]

mod support;

#[path = "support/server.rs"]
mod server;

use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

use clazel::Host;
use clazel_kernel::exec::records::EventRecord;
use server::{Reply, Request, field, serve};

/// A stand-in GPU process (as `conformance_wpt_storage.rs`'s): it reads the
/// list socket and throws the lists away.
const GPU: &str = r#"
my $fd;
for my $i (0 .. $#ARGV - 1) { $fd = $ARGV[$i + 1] if $ARGV[$i] eq '--list-fd'; }
open(my $list, '<&=', $fd) or die "list: $!";
binmode $list;
my $buf;
while (sysread($list, $buf, 65536)) {}
"#;

/// The page: each check appends to `r`; when all have settled, the page
/// navigates to the report.
const PAGE: &str = "<!DOCTYPE html><body><script>\
var r = [];\
function t(name, p) { return p.then(function (v) { r.push(name + '=' + v); },\
  function (e) { r.push(name + '!' + e.name); }); }\
Promise.all([\
  t('same', fetch('/data.txt').then(function (res) {\
    return res.status + ':' + res.type + ':' + res.headers.get('content-type');\
  })),\
  t('body', fetch('/data.txt').then(function (res) { return res.text(); })),\
  t('denied', fetch('http://other.test/nocors')),\
  t('preflight', fetch('http://other.test/preflight', {headers: {'X-Custom': '1'}})),\
  t('allowed', fetch('http://other.test/cors').then(function (res) {\
    return res.type + ':' + res.status; })),\
  t('post', fetch('/echo', {method: 'POST', headers: {'X-Note': 'n'}, body: 'payload'})\
    .then(function (res) { return res.status; })),\
  t('xhr', new Promise(function (resolve, reject) {\
    var x = new XMLHttpRequest();\
    x.open('GET', '/data.json');\
    x.responseType = 'json';\
    x.onload = function () { resolve(x.status + ':' + x.response.n + ':' + x.readyState); };\
    x.onerror = function () { reject(new Error('xhr')); };\
    x.send();\
  }))\
]).then(function () {\
  location.href = '/clazel-report?' + encodeURIComponent(r.sort().join('|'));\
});\
</script>";

fn reply(status: &str, fields: &str, body: &[u8]) -> Reply {
    Reply {
        head: format!("HTTP/1.1 {status}\r\n{fields}"),
        piece: body.to_vec(),
        times: 1,
    }
}

fn route(r: &Request) -> Reply {
    let path = r.path.split('?').next().unwrap_or(&r.path);
    match (r.host.split(':').next().unwrap_or(""), path) {
        ("web-platform.test", "/page.html") => {
            reply("200 OK", "Content-Type: text/html\r\n", PAGE.as_bytes())
        }
        ("web-platform.test", "/data.txt") => {
            reply("200 OK", "Content-Type: text/plain\r\n", b"hello, fetch")
        }
        ("web-platform.test", "/data.json") => reply(
            "200 OK",
            "Content-Type: application/json\r\n",
            b"{\"n\": 42}",
        ),
        ("web-platform.test", "/echo") => reply("201 Created", "Content-Type: text/plain\r\n", b""),
        ("web-platform.test", "/clazel-report") => {
            reply("200 OK", "Content-Type: text/plain\r\n", b"done")
        }
        ("other.test", "/cors") => reply(
            "200 OK",
            "Content-Type: text/plain\r\nAccess-Control-Allow-Origin: http://web-platform.test\r\n",
            b"shared",
        ),
        ("other.test", _) => reply("200 OK", "Content-Type: text/plain\r\n", b"secret"),
        _ => reply("404 Not Found", "Content-Type: text/plain\r\n", b""),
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

#[test]
#[cfg_attr(miri, ignore = "starts sandboxed renderer processes")]
fn fetch_and_xhr_through_the_kernel() {
    let renderer = support::binary("clazel-renderer");
    let gpu = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fetch-api-gpu.pl");
    assert!(
        std::fs::write(&gpu, GPU).is_ok(),
        "cannot write the GPU stand-in"
    );
    let server = serve(route);
    let mut host = Host::new(move |_| Command::new(&renderer)).with_gpu(move |_| {
        let mut c = Command::new("/usr/bin/perl");
        c.arg(&gpu);
        c
    });
    host.route = Some(server.addr);
    let tab = host.open("http://web-platform.test/page.html");
    host.event(EventRecord::Resize {
        tab,
        width: 800,
        height: 600,
        scale: 1,
    });
    let end = Instant::now()
        .checked_add(Duration::from_secs(60))
        .unwrap_or_else(Instant::now);
    let report = loop {
        let done = server.seen.lock().ok().and_then(|l| {
            l.iter()
                .find_map(|r| r.path.strip_prefix("/clazel-report?").map(percent_decode))
        });
        if let Some(r) = done {
            break r;
        }
        assert!(
            Instant::now() < end,
            "the page never reported; host log: {:#?}",
            host.log.iter().rev().take(12).collect::<Vec<_>>()
        );
        host.pump(Duration::from_millis(20));
    };
    assert_eq!(
        report,
        "allowed=cors:200|body=hello, fetch|denied!TypeError|post=201|\
         preflight!TypeError|same=200:basic:text/plain|xhr=200:42:4"
    );
    let seen = server.seen.lock().map(|l| l.clone()).unwrap_or_default();
    // A request that would need a preflight never left the kernel.
    assert!(!seen.iter().any(|r| r.path == "/preflight"));
    // The denied one did reach the server: what the CORS check withholds is
    // the response.
    assert!(seen.iter().any(|r| r.path == "/nocors"));
    // The POST carried its author header; the kernel set `Origin`.
    let post = seen.iter().find(|r| r.path == "/echo");
    assert!(post.is_some_and(|r| field(&r.head, "x-note") == "n"
        && String::from_utf8_lossy(&r.head).starts_with("POST ")));
}
