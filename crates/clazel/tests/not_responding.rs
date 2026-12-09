//! Phase-7.md 7.0(g): a page that never yields, in real sandboxed renderers
//! and real GPU processes, against the host's detection (`clazel_renderer::renderers`
//! says what the host observes) and the kernel's notice (`theorem_not_responding`).
//!
//! - A `while (true) {}` in a visible (sized) tab: after the host's time, the
//!   kernel shows the notice for that tab and no other. "Wait" takes it down,
//!   and the page, still stuck, gets it again no sooner than the whole time.
//!   "End" kills that renderer only: the other tab still paints.
//! - The same page in a tab the host never sized: the host reports it, and
//!   the kernel shows nothing.
//! - A page that works in a `setTimeout` loop, given a click every second for
//!   four times the host's time: it reads them (each is answered with a
//!   paint, or else the host's probe, the tab's size again, is), and it never
//!   gets the notice.
//!
//! The host's time is shortened to [`AFTER`]. A loaded runner can take longer
//! than that to start a renderer, so a check that a tab got no notice starts
//! at its first paint.
//!
//! macOS on Apple silicon only (the GPU process's only backend); without a
//! Metal device every case says so and passes, except under CI.
#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

mod support;

#[path = "support/server.rs"]
mod server;

use std::process::Command;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use clazel::Host;
use clazel_kernel::exec::records::{EventRecord, OutputRecord};
use server::{Reply, Request, Server, serve};

/// The host's time in these tests (10 seconds in the browser).
const AFTER: Duration = Duration::from_secs(3);

/// The longest any wait here may take: it only guards against a hang.
const LIMIT: Duration = Duration::from_secs(120);

/// One case at a time: each starts several sandboxed processes.
static ONE: Mutex<()> = Mutex::new(());

const DEJAVU: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../clazel-font/tests/data/fonts-dejavu/DejaVuSerif.ttf"
);

const STUCK: &str = "<!DOCTYPE html><p>stuck</p><script>while (true) {}</script>";

const GOOD: &str = "<!DOCTYPE html><title>good</title><p>good</p>";

/// Work in a `setTimeout` loop that changes nothing on the page, so a paint
/// comes only from a probe.
const BUSY: &str = "<!DOCTYPE html><p>busy</p><script>\
    let n = 0;\
    function work() { for (let i = 0; i < 100000; i++) { n = (n + i) % 1000003; } setTimeout(work, 0); }\
    work();\
    </script>";

/// Whether to run at all: a Metal device, or fail under CI. Builds the
/// renderer and the GPU process first.
fn runs() -> bool {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let built = Command::new(cargo)
        .args([
            "build",
            "--quiet",
            "-p",
            "clazel-gpu",
            "-p",
            "clazel-renderer",
        ])
        .status();
    assert!(
        built.is_ok_and(|s| s.success()),
        "cannot build the binaries"
    );
    match clazel_gpu::metal::MetalBackend::new() {
        Ok(_) => true,
        Err(e) => {
            eprintln!("not_responding: skipped: no Metal device ({})", e.what);
            assert!(std::env::var_os("CI").is_none(), "no Metal device under CI");
            false
        }
    }
}

fn pages() -> Server {
    serve(|r: &Request| {
        let body = match r.path.as_str() {
            "/stuck" => STUCK,
            "/busy" => BUSY,
            _ => GOOD,
        };
        Reply {
            head: "HTTP/1.1 200 OK\r\nContent-Type: text/html\r\n".to_owned(),
            piece: body.as_bytes().to_vec(),
            times: 1,
        }
    })
}

/// A host with the real renderer and GPU process, routed to `server`.
fn host(server: &Server) -> Host {
    let renderer = support::binary("clazel-renderer");
    let gpu = renderer.with_file_name("clazel-gpu");
    let mut host = Host::new(move |_| {
        let mut c = Command::new(&renderer);
        c.args(["--font", DEJAVU]);
        c
    })
    .with_gpu(move |_| Command::new(&gpu));
    host.route = Some(server.addr);
    host.renderers.after = AFTER;
    host
}

/// Open a tab at `path`, sized if `visible`: its id.
fn open(host: &mut Host, path: &str, visible: bool) -> u64 {
    let tab = host.open(&format!("http://pages.test{path}"));
    if visible {
        size(host, tab);
    }
    tab
}

fn size(host: &mut Host, tab: u64) {
    host.event(EventRecord::Resize {
        tab,
        width: 400,
        height: 300,
        scale: 1,
    });
}

/// Pump until `done`, for at most [`LIMIT`]; whether it came.
fn until(host: &mut Host, mut done: impl FnMut(&mut Host) -> bool) -> bool {
    let start = Instant::now();
    while start.elapsed() < LIMIT {
        if done(host) {
            return true;
        }
        host.pump(Duration::from_millis(20));
    }
    false
}

/// Pump for `wait`.
fn pump_for(host: &mut Host, wait: Duration) {
    let start = Instant::now();
    while start.elapsed() < wait {
        host.pump(Duration::from_millis(20));
    }
}

/// Take a `Paint` for `tab` out of the host's queue: whether there was one.
fn took_paint(host: &mut Host, tab: u64) -> bool {
    let before = host.shown.len();
    host.shown
        .retain(|o| !matches!(o, OutputRecord::Paint { tab: t, .. } if *t == tab));
    host.shown.len() != before
}

fn renderer_of(host: &Host, tab: u64) -> Option<u64> {
    host.state
        .renderers
        .iter()
        .find(|r| r.tab == tab)
        .map(|r| r.id)
}

#[test]
fn a_stuck_visible_tab_gets_the_notice_wait_shows_it_again_and_end_spares_the_other_tab() {
    let _one = ONE
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if !runs() {
        return;
    }
    let server = pages();
    let mut host = host(&server);
    let good = open(&mut host, "/good", true);
    assert!(
        until(&mut host, |h| took_paint(h, good)),
        "the good tab never painted"
    );
    let stuck = open(&mut host, "/stuck", true);
    let stuck_renderer = renderer_of(&host, stuck);
    assert!(
        until(&mut host, |h| h.renderers.notices().contains(&stuck)),
        "the stuck tab never got the notice"
    );
    assert_eq!(
        host.renderers.notices(),
        vec![stuck],
        "only the stuck tab has the notice"
    );

    // Wait: the notice goes, and comes back no sooner than the host's time.
    host.renderers.wait(stuck);
    assert!(host.renderers.notices().is_empty());
    let waited = Instant::now();
    assert!(
        until(&mut host, |h| h.renderers.notices().contains(&stuck)),
        "the still-stuck tab never got the notice again"
    );
    assert!(
        waited.elapsed() >= AFTER,
        "the notice came back after {:?}",
        waited.elapsed()
    );

    // End: that renderer only.
    let live = host.live();
    let ended = host.renderers.renderer_of(stuck);
    assert_eq!(ended, stuck_renderer, "the notice names the stuck renderer");
    ended.into_iter().for_each(|id| host.end_renderer(id));
    assert_eq!(host.live(), live - 1);
    assert!(host.renderers.notices().is_empty());
    assert!(renderer_of(&host, stuck).is_none());
    assert!(stuck_renderer.is_some_and(|id| {
        host.log
            .iter()
            .any(|l| l.starts_with(&format!("renderer {id} exited: ended on the user's word")))
    }));
    assert!(renderer_of(&host, good).is_some());
    took_paint(&mut host, good);
    size(&mut host, good);
    assert!(
        until(&mut host, |h| took_paint(h, good)),
        "the good tab stopped painting"
    );
    assert!(host.renderers.notices().is_empty());
}

#[test]
fn a_stuck_background_tab_gets_no_notice() {
    let _one = ONE
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if !runs() {
        return;
    }
    let server = pages();
    let mut host = host(&server);
    let stuck = open(&mut host, "/stuck", false);
    let id = renderer_of(&host, stuck);
    assert!(id.is_some(), "no renderer for the tab");
    let id = id.unwrap_or(u64::MAX);
    let reported = format!("renderer {id}: no answer for");
    assert!(
        until(&mut host, |h| h
            .log
            .iter()
            .any(|l| l.starts_with(&reported))),
        "the host never reported the stuck renderer"
    );
    pump_for(&mut host, AFTER);
    assert!(
        host.renderers.notices().is_empty(),
        "a background tab got the notice"
    );
    assert!(server.seen.lock().is_ok_and(|s| s.len() == 1));
    assert_eq!(host.live(), 1, "the kernel ended the renderer");
    host.end_renderer(id);
    assert_eq!(host.live(), 0);
}

#[test]
fn a_busy_page_that_yields_never_gets_the_notice() {
    let _one = ONE
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if !runs() {
        return;
    }
    let server = pages();
    let mut host = host(&server);
    let busy = open(&mut host, "/busy", true);
    assert!(
        until(&mut host, |h| took_paint(h, busy)),
        "the busy tab never painted"
    );
    let id = renderer_of(&host, busy);
    assert!(id.is_some(), "no renderer for the tab");
    let id = id.unwrap_or(u64::MAX);
    let from = host.log.len();
    // Clicks on still text, for four times the host's time.
    let start = Instant::now();
    while start.elapsed() < AFTER * 4 {
        host.event(EventRecord::Input {
            tab: busy,
            kind: 0,
            x: 10,
            y: 10,
            negative: false,
            delta: 0,
            key: 0,
        });
        pump_for(&mut host, AFTER / 3);
        assert!(
            host.renderers.notices().is_empty(),
            "the busy tab got the notice"
        );
    }
    let reported = format!("renderer {id}: no answer for");
    let later = host.log.get(from..).unwrap_or_default();
    assert!(
        !later.iter().any(|l| l.starts_with(&reported)),
        "the host reported a busy page"
    );
    assert_eq!(host.live(), 1);
}
