//! Hostile scripts (phase-7.md item 7.19, exit criterion 5) in real
//! sandboxed `clazel-renderer` processes, through the kernel host, as
//! `clazel` runs them: each page is a user script (kind 1), which the
//! renderer runs in an empty document with its own limits
//! (`clazel_renderer::page::scripts::limits` and `loop_limits`, the
//! renderer README's "Limits").
//!
//! Two kinds of page:
//!
//! - **Pages a limit stops.** Each must end with the limit's own error, which
//!   the renderer reports on standard error as an uncaught exception, and the
//!   renderer must exit normally (status 0) after it: no panic (status 101),
//!   no host stack overflow (`SIGABRT` or `SIGSEGV`), no `SIGSYS`. The host's
//!   `exited` line carries the status and the renderer's standard error.
//! - **Pages that never return to the event loop** (`while (true) {}`,
//!   `(a+)+b` on a long input, a `MutationObserver` that mutates in its
//!   callback, a microtask that queues itself). No limit stops them, as in
//!   other engines (7.10 says so of the regular expression). 7.0(g) decides
//!   what happens: the host ends the renderer on the user's word
//!   ([`clazel::Host::end_renderer`]), and the kernel forgets its tab as for
//!   any other exit. The host's offer after 10 seconds without an
//!   event-loop turn, and the tab's "this page stopped responding" notice,
//!   are not built yet (see the renderer README's "Limits"); this test plays
//!   the user.
//!
//! In both, a well-behaved tab runs beside the hostile ones, and the host's
//! log of it must be exactly its log when it runs alone: nothing a hostile
//! page did reached another tab.
//!
//! Sizes are the plan's (10^6 nested arrays, 10^6 timers, a string doubled
//! towards 1 GiB) except where a limit is reached long before: the string
//! stops at the renderer's 512 MiB heap, and the backtrack stack at its
//! 1 Mi entries, with an input of 2 Mi characters. Under Miri nothing here
//! runs: every test spawns processes and calls the OS sandbox.
#![cfg(unix)]

mod support;

use std::process::Command;
use std::time::{Duration, Instant};

use clazel::Host;
use support::binary;

const LONG: Duration = Duration::from_secs(120);

const GOOD_URL: &str = "https://good.test/";

/// The well-behaved tab's script: a cookie and a storage item.
const GOOD: &str = "document.cookie = 'mark=g; Path=/'; document.cookie; \
     localStorage.setItem('mark', 'g'); localStorage.getItem('mark'); localStorage.length;";

/// The lines the host logged for renderer `id`, with the id taken out.
fn lines_of(host: &Host, id: u64) -> Vec<String> {
    let prefix = format!("renderer {id} ");
    host.log
        .iter()
        .filter_map(|l| l.strip_prefix(&prefix).map(str::to_owned))
        .collect()
}

/// A host whose renderers are the real, sandboxed `clazel-renderer`.
fn host() -> Host {
    let renderer = binary("clazel-renderer");
    Host::new(move |_| Command::new(&renderer))
}

/// The well-behaved tab's log when it runs alone.
fn baseline() -> Vec<String> {
    let mut alone = host();
    alone.open_tab(GOOD_URL, GOOD);
    assert!(alone.run(LONG), "{:#?}", alone.log);
    let lines = lines_of(&alone, 0);
    assert!(
        lines.iter().any(|l| l.contains("result \"g")),
        "the well-behaved renderer did not run (a sandbox layer refused?): {lines:#?}"
    );
    lines
}

/// `n` copies of `s`.
fn rep(s: &str, n: usize) -> String {
    s.repeat(n)
}

/// The pages a limit stops: a name, the script, and what the renderer's
/// standard error must say.
fn limited_pages() -> Vec<(&'static str, String, &'static str)> {
    let m = 1_000_000;
    vec![
        (
            "unbounded recursion (the value stack)",
            "function f() { return f() + 1; } f();".to_owned(),
            "uncaught RangeError: Maximum call stack size exceeded",
        ),
        (
            "recursion through a built-in (nested native calls)",
            "function f() { [1].forEach(f); } f();".to_owned(),
            "uncaught RangeError: Maximum call stack size exceeded",
        ),
        (
            "recursion through ToPrimitive (nested runs of the interpreter)",
            "var o = { toString: function () { return '' + o; } }; '' + o;".to_owned(),
            "uncaught RangeError: Maximum call stack size exceeded",
        ),
        (
            "a string doubled towards 1 GiB (the heap)",
            "var s = 'x'; for (var i = 0; i < 30; i++) s = s + s;".to_owned(),
            "uncaught RangeError: Out of memory: the heap limit was reached",
        ),
        (
            "a long input against a growing backtrack stack (the RegExp backtrack stack)",
            "/(?:a|b)*c/.test('a'.repeat(1 << 21));".to_owned(),
            "uncaught RangeError: Maximum regular expression backtracking depth exceeded",
        ),
        (
            "10^6 nested arrays in source (the nesting depth)",
            format!("var x = {}{};", rep("[", m), rep("]", m)),
            "uncaught SyntaxError: script nested too deeply",
        ),
        (
            "10^6 nested object literals in source (the nesting depth)",
            format!("var x = {}1{};", rep("({a:", m), rep("})", m)),
            "uncaught SyntaxError: script nested too deeply",
        ),
        (
            "deep source in eval, 31 native calls deep (both limits at once)",
            format!(
                "var n = 0; var src = 'x={}1'; \
                 function f() {{ n++; if (n < 31) [1].forEach(f); else eval(src); }} f();",
                rep("({a:", 100_000)
            ),
            "uncaught SyntaxError",
        ),
        (
            "10^6 nested arrays in JSON (the nesting depth)",
            "JSON.parse('['.repeat(1000000) + ']'.repeat(1000000));".to_owned(),
            "uncaught SyntaxError",
        ),
        (
            "a deep array to JSON.stringify (the nesting depth)",
            "var a = []; for (var i = 0; i < 10000; i++) a = [a]; JSON.stringify(a);".to_owned(),
            "uncaught RangeError",
        ),
        (
            "10^6 timers (pending timers)",
            "for (var i = 0; i < 1000000; i++) setTimeout(function () {}, 100000);".to_owned(),
            "uncaught RangeError: too many active timers",
        ),
        (
            "a prototype chain past the VM's walk (its bound)",
            "var o = {}; for (var i = 0; i < 100001; i++) o = Object.create(o); o.x;".to_owned(),
            "uncaught RangeError: Maximum prototype chain length exceeded",
        ),
    ]
}

#[test]
#[cfg_attr(miri, ignore = "spawns processes and calls the OS sandbox")]
fn pages_a_limit_stops_end_with_its_error_and_leave_other_tabs_alone() {
    let baseline = baseline();
    let pages = limited_pages();
    let mut host = host();
    for (k, (_, script, _)) in pages.iter().enumerate() {
        host.open_tab(&format!("https://hostile{k}.test/"), script);
    }
    let good = u64::try_from(pages.len()).unwrap_or(u64::MAX);
    host.open_tab(GOOD_URL, GOOD);
    let started = Instant::now();
    assert!(host.run(LONG), "renderers still alive: {:#?}", host.log);
    println!(
        "{} hostile pages ended in {:?}",
        pages.len(),
        started.elapsed()
    );
    for (id, (name, _, says)) in (0u64..).zip(pages.iter()) {
        let lines = lines_of(&host, id);
        let ends: Vec<&String> = lines.iter().filter(|l| l.starts_with("exited: ")).collect();
        assert!(
            matches!(ends.as_slice(), [end] if end.contains("exit status: 0") && end.contains(says)),
            "{name} (renderer {id}) did not end normally with {says:?}: {lines:#?}"
        );
    }
    assert_eq!(
        lines_of(&host, good),
        baseline,
        "the well-behaved tab differs from running alone"
    );
}

/// The pages that never return to the event loop.
fn stuck_pages() -> Vec<(&'static str, String)> {
    vec![
        ("while (true) {}", "while (true) {}".to_owned()),
        (
            "(a+)+b on a long input",
            "/(a+)+b/.test('a'.repeat(5000));".to_owned(),
        ),
        (
            "a MutationObserver that mutates in its callback",
            "var n = 0; var root = document.documentElement;\n\
             new MutationObserver(function () { n++; root.setAttribute('n', String(n)); })\n\
             .observe(root, { attributes: true });\n\
             root.setAttribute('n', '0');"
                .to_owned(),
        ),
        (
            "a microtask that queues itself",
            "function f() { queueMicrotask(f); } f();".to_owned(),
        ),
    ]
}

#[test]
#[cfg_attr(miri, ignore = "spawns processes and calls the OS sandbox")]
fn pages_that_never_yield_leave_other_tabs_alone_and_are_ended_by_the_host() {
    let baseline = baseline();
    let pages = stuck_pages();
    let mut host = host();
    for (k, (_, script)) in pages.iter().enumerate() {
        host.open_tab(&format!("https://stuck{k}.test/"), script);
    }
    let good = u64::try_from(pages.len()).unwrap_or(u64::MAX);
    host.open_tab(GOOD_URL, GOOD);
    // The well-behaved tab finishes while the others spin.
    let end = Instant::now()
        .checked_add(LONG)
        .unwrap_or_else(Instant::now);
    let done = |host: &Host| {
        lines_of(host, good)
            .iter()
            .any(|l| l.starts_with("exited: "))
    };
    while !done(&host) && Instant::now() < end {
        host.pump(Duration::from_millis(100));
    }
    assert_eq!(
        lines_of(&host, good),
        baseline,
        "the well-behaved tab differs from running alone"
    );
    // A second more of spinning: every stuck renderer is still there, and
    // nothing has ended it but the user.
    let settle = Instant::now()
        .checked_add(Duration::from_secs(1))
        .unwrap_or_else(Instant::now);
    while Instant::now() < settle {
        host.pump(Duration::from_millis(100));
    }
    let n = pages.len();
    assert_eq!(host.live(), n, "{:#?}", host.log);
    // 7.0(g): the user's word ends each, at once.
    for (id, (name, _)) in (0u64..).zip(pages.iter()) {
        let asked = Instant::now();
        host.end_renderer(id);
        assert!(asked.elapsed() < Duration::from_secs(5), "{name}");
        let lines = lines_of(&host, id);
        assert!(
            lines
                .iter()
                .any(|l| l.starts_with("exited: ended on the user's word")),
            "{name} (renderer {id}): {lines:#?}"
        );
    }
    assert_eq!(host.live(), 0, "{:#?}", host.log);
    // The kernel forgot them: navigating one of their tabs spawns nothing.
    for id in 0..u64::try_from(n).unwrap_or(0) {
        host.navigate_tab(id, "http://after.test/");
        assert_eq!(host.live(), 0, "the kernel still has renderer {id}");
    }
}
