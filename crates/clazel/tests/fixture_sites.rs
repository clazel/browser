//! Phase 7's exit demo (phase-7.md item 7.20, exit criterion 3): the fixture
//! sites of `tests/fixtures/sites/` served by an in-process server, fetched
//! by the proven kernel (`step_real`, through the host), parsed and run by a
//! real sandboxed `clazel-renderer` in its graphical mode, and driven by the
//! user's input as the kernel's `Input` events: keys (item 7.14), which the
//! renderer turns into `keydown`, `keypress`, the text input and `keyup` at
//! the focused element, with their default actions (Tab moves focus, Enter
//! clicks a link or a button, Space clicks a checkbox).
//!
//! - **HN** (`hn/`): collapsing a comment hides its subtree, and its count
//!   label says how many it hid; expanding it shows them again.
//! - **TodoMVC** (`todomvc/`) in seven builds: plain ES5, Mithril, Preact,
//!   React, Vue, Svelte, and jQuery with Handlebars and Director: add three
//!   items, complete one, filter "Active", delete one.
//! - **The Wikipedia-shaped page** (`wiki/`): its scripts run without an
//!   uncaught exception, the table of contents collapses, and the collapsed
//!   state survives a reload through `localStorage`.
//!
//! The DOM is checked after each step. A page's data leaves its sandbox only
//! through the kernel, so the test serves a probe after each fixture's own
//! scripts (`fixture_sites/probe.js` and the fixture's `snap-*.js`), which
//! writes what the step checks into `document.title`; the renderer sends the
//! title to the kernel, and the test reads it from the kernel's state. The
//! fixture files themselves are served unchanged; the probe's `script` is
//! added before `</body>`, as WPT's runner adds its report script.
//!
//! Clicks are not used: they need the element's position, which the page
//! cannot report (no `getBoundingClientRect` yet) and the test cannot read
//! from the display list without decoding glyphs. Keys reach every control the
//! steps use, by Tab.
//!
//! Screenshots: phase-7.md asks for 5.25's screenshot comparison at each
//! step. 5.25's runner exists (`tests/reftest/`, run by `browse_gpu.rs` on
//! macOS and Linux) but there is no stored screenshot to compare a fixture
//! against on CI's platforms (`fixtures/hn/README.md`: the one stored image
//! is one Mac's, and CI's lavapipe image is not made yet), so no step here
//! is checked by pixels.
//!
//! A step passes when the probe reports what it expects within the step's
//! time. Every step that does not pass is in [`KNOWN`] with the reason, and a
//! step listed there that passes fails the run, so the list is exact. Steps
//! after a failed one in the same fixture are not run, and are reported. The
//! run prints one `clazel-conformance:` line.
#![cfg(unix)]

mod support;

#[path = "support/server.rs"]
mod server;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use clazel::Host;
use clazel_kernel::exec::records::EventRecord;
use server::{Reply, Request, Server, serve};

/// Where every fixture is served.
const ORIGIN: &str = "http://sites.test";

/// The probe and the snapshots (module docs).
const PROBE: &str = include_str!("fixture_sites/probe.js");
const SNAP_TODOMVC: &str = include_str!("fixture_sites/snap-todomvc.js");
const SNAP_HN: &str = include_str!("fixture_sites/snap-hn.js");
const SNAP_WIKI: &str = include_str!("fixture_sites/snap-wiki.js");

/// How long a step may take to show what it expects.
const STEP: Duration = Duration::from_secs(30);

/// The most Tab presses to reach a control.
const MAX_TABS: usize = 40;

/// A stand-in GPU process, as in `conformance_wpt_storage.rs`: it reads the
/// list socket and throws the lists away, so the renderer runs in its
/// graphical mode (the one that runs scripts) with nothing drawn.
const GPU: &str = r#"
my $fd;
for my $i (0 .. $#ARGV - 1) { $fd = $ARGV[$i + 1] if $ARGV[$i] eq '--list-fd'; }
open(my $list, '<&=', $fd) or die "list: $!";
binmode $list;
my $buf;
while (sysread($list, $buf, 65536)) {}
"#;

/// The keys the steps press: the `key` of the kernel's `Input` (kind 2),
/// as the renderer reads it (`clazel-renderer`'s `key_input`).
const TAB: u64 = 9;
const ENTER: u64 = 13;
const SPACE: u64 = 32;

/// The steps that do not pass, and why: (fixture, step, reason).
const KNOWN: &[(&str, &str, &str)] = &[
    (
        "TodoMVC, plain ES5",
        "adds a first item",
        "its view parses each item's markup with DOMParser, which is not exposed: \
         it makes a second Document, and clazel-dom's model holds one Document per arena",
    ),
    (
        "TodoMVC, jQuery",
        "adds a first item",
        "jQuery 3 calls document.implementation.createHTMLDocument as it loads, \
         so jQuery is never defined: DOMImplementation is not exposed (a second \
         Document, as DOMParser)",
    ),
    (
        "TodoMVC, Mithril",
        "loads with an empty list",
        "Mithril's router calls window.scrollTo (CSSOM View, whose IDL is not \
         vendored), and its views set element.style.display (CSSOM's \
         CSSStyleProperties, not exposed)",
    ),
    (
        "TodoMVC, React",
        "loads with an empty list",
        "React DOM reads document.createElement('div').style as it loads and \
         tests properties in it: HTMLElement.style (CSSOM's CSSStyleProperties) \
         is not exposed",
    ),
    (
        "TodoMVC, Vue",
        "loads with an empty list",
        "Vue's mount tests `el instanceof SVGElement`: SVGElement is not exposed \
         (the SVG IDL is not vendored)",
    ),
    (
        "TodoMVC, Svelte",
        "adds a first item",
        "the app makes each item's id with crypto.randomUUID: Web Crypto is not \
         exposed, and randomUUID is [SecureContext], which http://sites.test is \
         not (a browser would refuse it there too)",
    ),
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sites")
}

fn reply(status: &str, content_type: &str, body: Vec<u8>) -> Reply {
    Reply {
        head: format!("HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\n"),
        piece: body,
        times: 1,
    }
}

/// The page with the probe's scripts added before its last `</body>` (or at
/// its end).
fn with_probe(page: &[u8]) -> Vec<u8> {
    let tag =
        b"<script src=\"/clazel-snapshot.js\"></script><script src=\"/clazel-probe.js\"></script>";
    let at = page
        .windows(7)
        .rposition(|w| w.eq_ignore_ascii_case(b"</body>"))
        .unwrap_or(page.len());
    let (head, tail) = page.split_at(at);
    [head, tag.as_slice(), tail].concat()
}

/// What the server answers for `path`, for a fixture whose snapshot is
/// `snapshot`.
fn route(path: &str, snapshot: &'static str) -> Reply {
    let path = path.split(['?', '#']).next().unwrap_or(path);
    match path {
        "/clazel-probe.js" => return reply("200 OK", "text/javascript", PROBE.into()),
        "/clazel-snapshot.js" => return reply("200 OK", "text/javascript", snapshot.into()),
        _ => {}
    }
    let rel = path.trim_start_matches('/');
    let rel = if rel.is_empty() || rel.ends_with('/') {
        format!("{rel}index.html")
    } else {
        rel.to_owned()
    };
    if rel.contains("..") {
        return reply("404 Not Found", "text/plain", Vec::new());
    }
    let Ok(body) = std::fs::read(root().join(&rel)) else {
        return reply("404 Not Found", "text/plain", Vec::new());
    };
    let (content_type, body) = match rel.rsplit('.').next().unwrap_or("") {
        "js" => ("text/javascript", body),
        "css" => ("text/css", body),
        "html" => ("text/html; charset=utf-8", with_probe(&body)),
        _ => ("text/plain", body),
    };
    reply("200 OK", content_type, body)
}

/// A probe report: its `KEY=VALUE` fields.
type Snap = BTreeMap<String, String>;

fn parse(report: &str) -> Snap {
    report
        .split('|')
        .filter_map(|f| f.split_once('='))
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect()
}

/// One fixture's run: a host of its own, its server and its tab.
struct Run {
    host: Host,
    _server: Server,
    tab: u64,
    url: String,
}

impl Run {
    fn open(path: &str, snapshot: &'static str, renderer: &Path, gpu: &Path) -> Run {
        let server = serve(move |r: &Request| route(&r.path, snapshot));
        let renderer = renderer.to_path_buf();
        let gpu = gpu.to_path_buf();
        let mut host = Host::new(move |_| Command::new(&renderer)).with_gpu(move |_| {
            let mut c = Command::new("/usr/bin/perl");
            c.arg(&gpu);
            c
        });
        host.route = Some(server.addr);
        let url = format!("{ORIGIN}{path}");
        let tab = host.open(&url);
        host.event(EventRecord::Resize {
            tab,
            width: 800,
            height: 600,
            scale: 1,
        });
        Run {
            host,
            _server: server,
            tab,
            url,
        }
    }

    /// The renderer that holds the tab now.
    fn renderer(&self) -> Option<u64> {
        self.host
            .state
            .renderers
            .iter()
            .find(|r| r.tab == self.tab)
            .map(|r| r.id)
    }

    /// The latest report of the tab's renderer.
    fn report(&self) -> Option<String> {
        let id = self.renderer()?;
        let t = self.host.state.titles.iter().find(|t| t.id == id)?;
        Some(String::from_utf8_lossy(&t.title).into_owned())
    }

    /// Pump until the report satisfies `ok`, or `limit` passes; the last
    /// report either way.
    fn wait(&mut self, limit: Duration, ok: impl Fn(&Snap) -> bool) -> Result<Snap, String> {
        let end = Instant::now()
            .checked_add(limit)
            .unwrap_or_else(Instant::now);
        loop {
            let report = self.report().unwrap_or_default();
            let snap = parse(&report);
            if ok(&snap) {
                return Ok(snap);
            }
            if Instant::now() >= end || self.host.live() == 0 {
                return Err(report);
            }
            self.host.pump(Duration::from_millis(10));
        }
    }

    fn key(&mut self, key: u64) {
        self.host.event(EventRecord::Input {
            tab: self.tab,
            kind: 2,
            x: 0,
            y: 0,
            negative: false,
            delta: 0,
            key,
        });
    }

    /// Press Tab until the focused element's description starts with
    /// `want`, or, for `want` of the form `PREFIX@LABEL`, starts with PREFIX
    /// and is in the item labelled LABEL.
    fn focus(&mut self, want: &str) -> Result<(), String> {
        let (prefix, label) = match want.split_once('@') {
            Some((p, l)) => (p, Some(format!("@{l}"))),
            None => (want, None),
        };
        let at = |s: &Snap| {
            s.get("focus").is_some_and(|f| {
                f.starts_with(prefix) && label.as_ref().is_none_or(|l| f.ends_with(l.as_str()))
            })
        };
        if self.wait(Duration::ZERO, at).is_ok() {
            return Ok(());
        }
        for _ in 0..MAX_TABS {
            let before = self.report().unwrap_or_default();
            let before = parse(&before).get("focus").cloned();
            self.key(TAB);
            let moved = self.wait(Duration::from_secs(5), |s| {
                s.get("focus") != before.as_ref()
            });
            match moved {
                Ok(s) if at(&s) => return Ok(()),
                Ok(_) => {}
                Err(r) => return Err(format!("Tab did not move the focus: {r}")),
            }
        }
        Err(format!(
            "no control {want:?} within {MAX_TABS} presses of Tab: {}",
            self.report().unwrap_or_default()
        ))
    }

    /// Do `act`, then wait for `expect`.
    fn step(&mut self, act: &Act, expect: &[(&str, &str)]) -> Result<(), String> {
        match act {
            Act::Load => {}
            Act::Type(target, text) => {
                self.focus(target)?;
                for c in text.chars() {
                    self.key(u64::from(c));
                }
                self.key(ENTER);
            }
            Act::Press(target, key) => {
                self.focus(target)?;
                self.key(*key);
            }
            Act::Reload => {
                let url = self.url.clone();
                self.host.navigate_tab(self.tab, &url);
            }
        }
        let matches = |s: &Snap| {
            expect
                .iter()
                .all(|(k, v)| s.get(*k).is_some_and(|got| got == v))
        };
        self.wait(STEP, matches).map(|_| ()).map_err(|r| {
            let want: Vec<String> = expect.iter().map(|(k, v)| format!("{k}={v}")).collect();
            format!("expected {}; the page reports: {r}", want.join("|"))
        })
    }

    /// End the renderer; its standard error's uncaught exceptions, and the
    /// paths the page asked for that the fixture does not have.
    fn finish(mut self) -> (Vec<String>, Vec<String>) {
        let ids = self.host.renderers.ids();
        for id in ids {
            self.host.end_renderer(id);
        }
        let uncaught = self
            .host
            .log
            .iter()
            .flat_map(|l| l.split("clazel-renderer: "))
            .filter(|l| l.to_ascii_lowercase().contains("uncaught "))
            .map(|l| l.trim().to_owned())
            .collect();
        let seen = self
            ._server
            .seen
            .lock()
            .map(|s| s.iter().map(|r| r.path.clone()).collect::<Vec<_>>())
            .unwrap_or_default();
        let missing = seen
            .into_iter()
            .filter(|p| route(p, "").head.contains(" 404 "))
            .collect();
        (uncaught, missing)
    }
}

/// What a step does before it checks.
enum Act {
    /// Nothing: the page loads.
    Load,
    /// Focus the control (by Tab), type the text, press Enter.
    Type(&'static str, &'static str),
    /// Focus the control (by Tab), press the key.
    Press(&'static str, u64),
    /// Navigate the tab to its URL again (the snapshot then reports a new
    /// `load`).
    Reload,
}

/// A step: its name, what it does and the fields the report must then have.
struct Step {
    name: &'static str,
    act: Act,
    expect: &'static [(&'static str, &'static str)],
}

/// A fixture: its name, page, snapshot and steps, and whether its scripts
/// must run without an uncaught exception (checked after the steps, as one
/// more step: [`CLEAN`]).
struct Fixture {
    name: &'static str,
    path: &'static str,
    snapshot: &'static str,
    steps: Vec<Step>,
    clean: bool,
}

/// The step a `clean` fixture adds after its own.
const CLEAN: &str = "runs its scripts without an uncaught exception";

/// HN's steps: collapse a reply, then the comment above it, expand that
/// comment (the reply stays collapsed), expand the reply.
fn hn_steps() -> Vec<Step> {
    const ALL: &str = "[-],[-],[-],[-],[-],[-],[-]";
    vec![
        Step {
            name: "loads with every comment shown",
            act: Act::Load,
            expect: &[("rows", "ada,ben,cy,dee,eli,fay,gus"), ("labels", ALL)],
        },
        Step {
            name: "collapses a reply",
            act: Act::Press("a.togg@ben", ENTER),
            expect: &[
                ("rows", "ada,ben/c,cy/h,dee,eli,fay,gus"),
                ("labels", "[-],[2 more],[-],[-],[-],[-],[-]"),
            ],
        },
        Step {
            name: "collapses the comment above it",
            act: Act::Press("a.togg@ada", ENTER),
            expect: &[
                ("rows", "ada/c,ben/c/h,cy/h,dee/h,eli,fay,gus"),
                ("labels", "[4 more],[2 more],[-],[-],[-],[-],[-]"),
            ],
        },
        Step {
            name: "expands it, and the collapsed reply stays collapsed",
            act: Act::Press("a.togg@ada", ENTER),
            expect: &[
                ("rows", "ada,ben/c,cy/h,dee,eli,fay,gus"),
                ("labels", "[-],[2 more],[-],[-],[-],[-],[-]"),
            ],
        },
        Step {
            name: "expands the reply",
            act: Act::Press("a.togg@ben", ENTER),
            expect: &[("rows", "ada,ben,cy,dee,eli,fay,gus"), ("labels", ALL)],
        },
    ]
}

/// The Wikipedia-shaped page's steps: load, collapse the table of contents,
/// reload (it stays collapsed), expand it.
fn wiki_steps() -> Vec<Step> {
    const BOX: &str = "input.toctogglecheckbox[checkbox]";
    const READY: &str = "startup,user.options,site,mediawiki.toc";
    vec![
        Step {
            name: "loads and runs its modules",
            act: Act::Load,
            expect: &[
                ("load", "1"),
                ("client", "js"),
                ("ready", READY),
                ("toc", "shown"),
            ],
        },
        Step {
            name: "collapses the table of contents",
            act: Act::Press(BOX, SPACE),
            expect: &[("toc", "hidden"), ("checked", "1"), ("stored", "1")],
        },
        Step {
            name: "keeps it collapsed after a reload",
            act: Act::Reload,
            expect: &[
                ("load", "2"),
                ("ready", READY),
                ("toc", "hidden"),
                ("checked", "1"),
            ],
        },
        Step {
            name: "expands it",
            act: Act::Press(BOX, SPACE),
            expect: &[("toc", "shown"), ("checked", "0"), ("stored", "")],
        },
    ]
}

/// TodoMVC's steps, the same for each framework (item 7.20).
fn todomvc_steps() -> Vec<Step> {
    vec![
        Step {
            name: "loads with an empty list",
            act: Act::Load,
            expect: &[("ready", "1"), ("items", "")],
        },
        Step {
            name: "adds a first item",
            act: Act::Type("input.new-todo", "one"),
            expect: &[("items", "one"), ("count", "1")],
        },
        Step {
            name: "adds a second item",
            act: Act::Type("input.new-todo", "two"),
            expect: &[("items", "one,two"), ("count", "2")],
        },
        Step {
            name: "adds a third item",
            act: Act::Type("input.new-todo", "three"),
            expect: &[("items", "one,two,three"), ("count", "3")],
        },
        Step {
            name: "completes the second item",
            act: Act::Press("input.toggle[checkbox]@two", SPACE),
            expect: &[("items", "one,two*+,three"), ("count", "2")],
        },
        Step {
            name: "filters Active",
            act: Act::Press("a[Active]", ENTER),
            expect: &[
                ("items", "one,three"),
                ("filter", "Active"),
                ("hash", "#/active"),
            ],
        },
        Step {
            name: "deletes the third item",
            act: Act::Press("button.destroy[]@three", ENTER),
            expect: &[("items", "one"), ("count", "1")],
        },
    ]
}

fn fixtures() -> Vec<Fixture> {
    vec![
        Fixture {
            name: "HN",
            path: "/hn/",
            snapshot: SNAP_HN,
            steps: hn_steps(),
            clean: true,
        },
        Fixture {
            name: "Wikipedia-shaped page",
            path: "/wiki/",
            snapshot: SNAP_WIKI,
            steps: wiki_steps(),
            clean: true,
        },
        Fixture {
            name: "TodoMVC, plain ES5",
            path: "/todomvc/javascript-es5/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, Mithril",
            path: "/todomvc/mithril/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, Preact",
            path: "/todomvc/preact/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, React",
            path: "/todomvc/react/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, Vue",
            path: "/todomvc/vue/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, Svelte",
            path: "/todomvc/svelte/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
        Fixture {
            name: "TodoMVC, jQuery",
            path: "/todomvc/jquery/",
            snapshot: SNAP_TODOMVC,
            steps: todomvc_steps(),
            clean: false,
        },
    ]
}

/// What a step gave.
enum Outcome {
    Pass,
    Fail(String),
    NotRun,
}

#[test]
#[cfg_attr(miri, ignore = "starts sandboxed renderer processes")]
fn fixture_sites_through_the_kernel() {
    let only = std::env::var("CLAZEL_FIXTURE_ONLY").unwrap_or_default();
    let renderer = support::binary("clazel-renderer");
    let gpu = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fixture-sites-gpu.pl");
    assert!(
        std::fs::write(&gpu, GPU).is_ok(),
        "cannot write the GPU stand-in"
    );
    let fixtures: Vec<Fixture> = fixtures()
        .into_iter()
        .filter(|f| f.name.contains(only.as_str()))
        .collect();
    // Each fixture in a thread of its own, with its own host and server.
    let runs: Vec<_> = fixtures
        .into_iter()
        .map(|f| {
            let (renderer, gpu) = (renderer.clone(), gpu.clone());
            std::thread::spawn(move || {
                let mut run = Run::open(f.path, f.snapshot, &renderer, &gpu);
                let mut outcomes = Vec::new();
                let mut failed = false;
                for s in &f.steps {
                    let o = if failed {
                        Outcome::NotRun
                    } else {
                        match run.step(&s.act, s.expect) {
                            Ok(()) => Outcome::Pass,
                            Err(e) => {
                                failed = true;
                                Outcome::Fail(e)
                            }
                        }
                    };
                    outcomes.push((s.name, o));
                }
                let (uncaught, missing) = run.finish();
                if f.clean {
                    let o = if uncaught.is_empty() {
                        Outcome::Pass
                    } else {
                        Outcome::Fail(uncaught.join("; "))
                    };
                    outcomes.push((CLEAN, o));
                }
                (f.name, outcomes, uncaught, missing)
            })
        })
        .collect();
    let (mut pass, mut xfail, mut not_run, mut total, mut problems) =
        (0usize, 0usize, 0usize, 0usize, Vec::new());
    for r in runs {
        let joined = r.join();
        assert!(joined.is_ok(), "a fixture's thread panicked");
        let Ok((name, outcomes, uncaught, missing)) = joined else {
            continue;
        };
        println!("{name}:");
        for m in &missing {
            println!("  not in the fixture (404): {m}");
        }
        for u in &uncaught {
            println!("  renderer said: {u}");
        }
        for (step, o) in outcomes {
            total = total.saturating_add(1);
            let known = KNOWN.iter().find(|(f, s, _)| *f == name && *s == step);
            match (o, known) {
                (Outcome::Pass, None) => {
                    pass = pass.saturating_add(1);
                    println!("  PASS {step}");
                }
                (Outcome::Pass, Some(_)) => {
                    pass = pass.saturating_add(1);
                    problems.push(format!("{name}: {step} passes but is listed in KNOWN"));
                }
                (Outcome::Fail(e), Some((_, _, why))) => {
                    xfail = xfail.saturating_add(1);
                    println!("  EXPECTED FAILURE {step}: {why}\n    {e}");
                }
                (Outcome::Fail(e), None) => {
                    println!("  FAIL {step}: {e}");
                    problems.push(format!(
                        "{name}: {step} fails and has no reason in KNOWN: {e}"
                    ));
                }
                (Outcome::NotRun, _) => {
                    not_run = not_run.saturating_add(1);
                    println!("  NOT RUN {step} (an earlier step failed)");
                }
            }
        }
    }
    println!(
        "clazel-conformance: suite=\"phase 7 fixture sites (item 7.20, through the kernel)\" pass={pass} xfail={xfail} notrun={not_run} fail={} total={total}",
        problems.len()
    );
    assert!(problems.is_empty(), "{problems:#?}");
}
