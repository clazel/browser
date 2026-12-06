//! The vendored WPT `html/webappapis/timers/`, `html/webappapis/microtask-queuing/`
//! and a listed subset of `html/semantics/scripting-1/` (phase-7.md exit
//! criterion 2), run through the page with the real `testharness.js`
//! (item 7.15).
//!
//! Each test is a page at `https://wpt.test/<path>`: an `.html` or `.htm`
//! file as it is, an `.any.js` or `.window.js` file inside a page that loads
//! the harness and the file's `// META: script=` scripts, as WPT's server
//! makes it. The page is parsed with the scripting flag on and run as the
//! renderer runs it (`Page::for_document`); its fetches are answered from the
//! vendored tree (a file that is not there, or a `.py` handler, is a 404);
//! `/resources/testharnessreport.js` is this runner's
//! (`support/testharnessreport.js`), which records each result. The page's
//! clock moves 10 ms at a time, running the event loop and the animation
//! frames, until the harness says it is done or 60 s of page time have
//! passed (the harness's own timeout is 10 s, or 60 s for `timeout=long`).
//!
//! `tests/wpt_html_expected.txt` is the committed result, one line per page:
//! `pass fail timeout notrun harness path`, where `harness` is the harness
//! status (`OK`, `ERROR`, `TIMEOUT`, `PRECONDITION_FAILED`, or `NONE` if it
//! never completed). A page is a pass when every subtest passed and the
//! harness is `OK`. Every page that is not a pass has a line in `KNOWN` with
//! its reason; the test fails if a page's line differs from the expected
//! file (a regression, or an improvement not written down), if a page that
//! is not a pass has no reason, or if a reason names a page that passes.
//! After a change, `CLAZEL_WPT_HTML_BLESS=1 cargo test -p clazel-web --test
//! wpt_html` writes the file; `CLAZEL_WPT_ONLY=text` runs the pages whose
//! path has the text, and `--nocapture` prints every subtest that failed.
//!
//! Not run: `.xhtml` and `.svg` pages (no XML parser), `.sub.` pages (they
//! need the server's substitutions), pages that are another page's frame or
//! helper (`resources/`, `support/`, `*-iframe.html`, `*-child.html`), and
//! the `.any.js` files whose `META: global` leaves out `window`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use clazel_encoding::labels::spec::Encoding;
use clazel_js::{Key, Limits, Result};
use clazel_treebuilder::exec::driver::parse_real;
use clazel_treebuilder::exec::types::EncFnsExec;
use clazel_web::page::NoHooks;
use clazel_web::scripting::time::Clock;
use clazel_web::scripting::{DocumentOptions, Page, Progress, Response};

struct NoEnc;

impl EncFnsExec for NoEnc {
    fn get_an_encoding(&self, _label: &[u32]) -> Option<u64> {
        None
    }

    fn extract_from_meta(&self, _content: &[u32]) -> Option<Vec<u32>> {
        None
    }
}

#[derive(Clone, Default)]
struct TestClock(Arc<Mutex<u64>>);

impl Clock for TestClock {
    /// Each reading is a microsecond after the last: a page that waits in a
    /// loop for the time to pass (`while (performance.now() < t)`) sees it
    /// pass, as on a real clock, and the run stays the same every time.
    fn now_us(&mut self) -> u64 {
        self.0.lock().map_or(0, |mut v| {
            *v = v.saturating_add(1);
            *v
        })
    }
}

const ORIGIN: &str = "https://wpt.test";
const REPORT: &str = include_str!("support/testharnessreport.js");
const EXPECTED: &str = include_str!("wpt_html_expected.txt");

/// The directories run whole.
const DIRS: &[&str] = &[
    "html/webappapis/timers",
    "html/webappapis/microtask-queuing",
];

/// The listed subset of `html/semantics/scripting-1/`: the script element's
/// own pages, its `execution-timing/` and `microtasks/` directories, and
/// the `noscript` element.
const SUBSET_DIRS: &[&str] = &[
    "html/semantics/scripting-1/the-script-element",
    "html/semantics/scripting-1/the-script-element/execution-timing",
    "html/semantics/scripting-1/the-script-element/microtasks",
    "html/semantics/scripting-1/the-noscript-element",
];

/// Pages that are not a pass, with the reason. Every page whose line in the
/// expected file is not a pass is here.
const KNOWN: &[(&str, &str)] = &[
    (
        "html/semantics/scripting-1/the-noscript-element/non-html-noscript.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_001.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_002.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_003.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_004.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_005.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_006.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_007.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_008.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_009.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_010.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/async_011.htm",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/change-src-attr-prepare-a-script.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/changing-src.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/data-url.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/dynamically-created-defer-script.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/emptyish-script-elements.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/005.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/006.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/007.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/008.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/009.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/010.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/011.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/012.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/013.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"head script #1\", \"end script #1\", \"inline script #2\"] length 4, go",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/014.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/015.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"head script #1\", \"head script #2\", \"end script #1\", \"external scri",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/015a.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/016.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"body script #1\", \"end script #1\", \"inline script #2\"] length 4, go",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/017.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"body script #1\", \"body script #2\", \"end script #1\", \"external scri",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/018.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"body script #2\", \"end script #1\", \"external script before doc writ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/019.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\", \"external #1 load\", \"inline ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/020.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"data URL script\", \"inline script #2\"] length 4, g",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/022.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\", \"inline script #2\"] length 4",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/023.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/024.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\", \"inline script #2\"] length 4",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/025.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline DOM script #1\", \"end script #1\", \"inline script #2\"] length",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/026.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/027.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/028.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"JS URL\", \"inline script #2\"] length 4, got [\"inli",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/030.html",
        "Document.links is not implemented in clazel-web",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/031.html",
        "Document.forms is not implemented in clazel-web",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/032.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/033.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/034.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/035.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/036.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: expected property 1 to be \"head script #1\" but got \"end script #1\" (expected array [\"inline script #1\", \"head script #1",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/037.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"head script #1\", \"end script #1\", \"inline script #2\"] length 4, go",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/038.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\", \"inline script #2\"] length 4",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/039.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/040.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/041.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/046.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\"] length 3, got [\"inline scrip",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/047.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\"] length 3, got [\"inline scrip",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/048.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"HEAD script start\", \"HEAD script end\", \"end script #1\", \"inline sc",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/049.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\"] length 3, got [\"inline scrip",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/050.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/051.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"script tags in DOM: 5\", \"inline script #2\"] lengt",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/052.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: expected property 0 to be \"script tags in DOM: 4\" but got \"script tags in DOM: 5\" (expected array [\"script tags in DOM:",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/053.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #1\", \"removed script\", \"external ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/056.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/057.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/058.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/059.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/060.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/061.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/062.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/063.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/064.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/065.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/066.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/067.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: Cannot read properties of undefined (reading 'cloneNode')",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/068.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/069.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/070.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/071.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/072.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/073.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/074.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/075.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/076.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"dynamically added inline script\", \"end script #1\", \"external scrip",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/077.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: Cannot read properties of undefined (reading 'removeChild')",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/078.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/079.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"onload handler\", \"onload ends\", \"javascript: URL\", \"timeout\"] leng",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/081.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end script #1\", \"external script #2\", \"inline script #2\", \"externa",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/082.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/083.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/084.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/085.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: expected property 0 to be \"external script #2\" but got \"external script #1\" (expected array [\"external script #2\", \"ext",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/086.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: expected property 0 to be \"external script #2\" but got \"external script #1\" (expected array [\"external script #2\", \"ext",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/088.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: expected property 0 to be \"external script #2\" but got \"external script #1\" (expected array [\"external script #2\", \"ext",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/091.html",
        "an HTMLScriptElement IDL attribute (async/noModule) is not bound",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/092.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [\"external script #1\"] length",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/094.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/095.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_unreached: Reached unreachable code",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/096.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/097.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/099.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/101.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/102.html",
        "never returns to the event loop (stopped by the runner's 30 s watchdog)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/105.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-defer-import.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-defer-noimport.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-external-import.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-external-module-import.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-external-module-noimport.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-external-noimport.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-import.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-module-import.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-module-noimport.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/106-noimport.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/107-import.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/107-noimport.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/108.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/109.html",
        "needs an iframe with its own document (nested browsing contexts are not built)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/111.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/112.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/113.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\"] length 2, got [\"inline script #1\"] length 1",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/116.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/117.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"fragment script #1\", \"end inline script #1\"] length 3, got [\"inlin",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/118.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end inline script #1\", \"external script #1\"] length 3, got [\"inlin",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/119.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end inline script #1\", \"external script #1\"] length 3, got [\"inlin",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/120.html",
        "document.implementation is not bound",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/122.html",
        "an HTMLScriptElement IDL attribute (async/noModule) is not bound",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/123.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/124.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #2\", \"inline script #1\", \"end inline script #2\"] length 3, got [\"inline ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/125.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/126.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/127.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\", \"end inline script #1\"]",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/128.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\", \"inline script #3\", \"en",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/129.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #3\", \"inline script #4\", \"end in",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/130.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\", \"end inline script #1\",",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/131.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #3\"] length 3, got [\"inline scri",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/132.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"external script #1\", \"inline script #2\"] length 3, got [\"inline sc",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/133.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #3\", \"end inline script #2\", \"in",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/134.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\", \"external script #1\"] l",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/135.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\", \"external script #1\"] l",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/136.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"external script #2\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/138.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #2\"] length 3, got [] length",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/139.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\", \"inline script #1\", \"end inline script #1\"] length 3, got [] leng",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/140.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"external script #1\"] length 2, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/141.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"end inline script #1\"] length 3, got [] length",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/142.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"end inline script #1\", \"external script #1\", \"inline script #2\"] l",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/143.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #3\"] length 3, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/144.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\"] length 1, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/145.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\"] length 1, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/146-href.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"external script #1\"] length 1, got [] length 0",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/147.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #3\", \"inline script #4\"] length ",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/148.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"inline script #1\", \"inline script #2\", \"inline script #4\"] length 3, got [\"inline scri",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/149.html",
        "document.write from a parser-inserted script: scripts run after the whole page is parsed (Page::for_document), so there is no input stream to write to",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/150-import.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/150-noimport.html",
        "getComputedStyle is not bound (clazel-web has no style system)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/execution-timing/non-external-no-import.html",
        "wrong script order; probable cause: scripts run in tree order after the whole page is parsed (Page::for_document), not as the parser reaches them: assert_array_equals: lengths differ, expected array [\"classic\", \"module\"] length 2, got [\"classic\"] length 1",
    ),
    (
        "html/semantics/scripting-1/the-script-element/load-error-events-1.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/load-error-events-2.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/load-error-events-3.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/checkpoint-after-window-onerror-module.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/checkpoint-after-window-onerror.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/checkpoint-after-workerglobalscope-onerror-module.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/checkpoint-after-workerglobalscope-onerror.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/evaluation-order-1.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/evaluation-order-2.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/evaluation-order-3.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/microtasks/evaluation-order-4.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/moving-between-documents-during-evaluation.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/nomodule-reflect.html",
        "an HTMLScriptElement IDL attribute (async/noModule) is not bound",
    ),
    (
        "html/semantics/scripting-1/the-script-element/nomodule-set-on-async-classic-script.html",
        "module scripts: link/evaluate is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/nomodule-set-on-external-module-script.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/nomodule-set-on-inline-classic-scripts.html",
        "module scripts: link/evaluate is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/nomodule-set-on-inline-module-script.html",
        "module scripts: Scope::parse_module (link/evaluate) is not implemented in clazel-js",
    ),
    (
        "html/semantics/scripting-1/the-script-element/promise-reject-and-remove.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/remove-src-attr-prepare-a-script.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-charset-01.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-charset-02.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-charset-03.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-crossorigin.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-defer.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-error-status-fires-error.html",
        "harness TIMEOUT with no failing subtest or exception reported (not yet diagnosed)",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-for-event.html",
        "harness OK: Script 0: Cannot read properties of undefined (reading 'getAttribute')",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-not-executed-after-shutdown.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-not-found-not-executed.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-onerror-insertion-point-1.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-onerror-insertion-point-2.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-onload-insertion-point.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-referrerpolicy-idl.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-supports.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-text-modifications-csp.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-text-modifications.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-text.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/script-type-and-language-js.html",
        "harness OK: Script should run with type=\"\": assert_equals: expected true but got false",
    ),
    (
        "html/semantics/scripting-1/the-script-element/scripting-enabled.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/src-empty-or-invalid-error-event-queued.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/semantics/scripting-1/the-script-element/svg-script-fragment-parsed-not-executed-on-clone.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/webappapis/microtask-queuing/queue-microtask-cross-realm-callback-report-exception.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/webappapis/microtask-queuing/queue-microtask-exceptions.any.js",
        "an exception thrown in a microtask is reported, but not to window.onerror/the error event in the order the test expects",
    ),
    (
        "html/webappapis/timers/errors.html",
        "the error event a timer's exception fires is an Event, not an ErrorEvent (ErrorEvent is not bound)",
    ),
    (
        "html/webappapis/timers/setinterval-cross-realm-callback-report-exception.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/webappapis/timers/settimeout-cross-realm-callback-report-exception.html",
        "testharness.js stops at `metas[i].name`: indexed access on an HTMLCollection needs the VM's exotic dispatch, which clazel-js-vm does not have yet",
    ),
    (
        "html/webappapis/timers/timer-nesting-not-inherited-in-microtask.html",
        "the runner's clock moves in 10 ms steps, so a 0 ms timer cannot be seen to run within 4 ms",
    ),
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/wpt-web")
}

/// The test pages, sorted.
fn pages() -> Vec<String> {
    let mut out = Vec::new();
    let mut add = |dir: &str, recurse: bool| {
        let mut stack = vec![root().join(dir)];
        while let Some(d) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&d) else {
                continue;
            };
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    if recurse {
                        stack.push(p);
                    }
                    continue;
                }
                let Ok(rel) = p.strip_prefix(root()) else {
                    continue;
                };
                let rel = rel.to_string_lossy().replace('\\', "/");
                if is_test(&rel) {
                    out.push(rel);
                }
            }
        }
    };
    for d in DIRS {
        add(d, true);
    }
    for d in SUBSET_DIRS {
        add(d, false);
    }
    out.sort();
    out.dedup();
    out
}

/// Whether `rel` is a test page this runner runs (module docs).
fn is_test(rel: &str) -> bool {
    let name = rel.rsplit('/').next().unwrap_or(rel);
    if rel.contains("/resources/") || rel.contains("/support/") || name.contains(".sub.") {
        return false;
    }
    if name.ends_with("-iframe.html") || name.ends_with("-child.html") {
        return false;
    }
    if name.ends_with(".html") || name.ends_with(".htm") || name.ends_with(".window.js") {
        return true;
    }
    if name.ends_with(".any.js") {
        let Ok(text) = std::fs::read_to_string(root().join(rel)) else {
            return false;
        };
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

/// The page's HTML: the file, or a page made for a `.js` test.
fn page_html(rel: &str, text: &str) -> String {
    if !rel.ends_with(".js") {
        return text.to_owned();
    }
    let name = rel.rsplit('/').next().unwrap_or(rel);
    let mut html = String::from(
        "<!DOCTYPE html>\n<script src=/resources/testharness.js></script>\n\
         <script src=/resources/testharnessreport.js></script>\n",
    );
    for s in meta(text, "script") {
        let _ = writeln!(html, "<script src=\"{s}\"></script>");
    }
    let _ = write!(
        html,
        "<div id=log></div>\n<script src=\"{name}\"></script>\n"
    );
    html
}

/// What the server answers for `url`.
fn serve(url: &str) -> Option<(String, Vec<u8>)> {
    let path = url.strip_prefix(ORIGIN)?;
    let path = path.split(['?', '#']).next().unwrap_or(path);
    if path == "/resources/testharnessreport.js" {
        return Some(("text/javascript".to_owned(), REPORT.as_bytes().to_vec()));
    }
    let rel = path.trim_start_matches('/');
    if rel.ends_with(".py") || rel.contains("..") {
        return None;
    }
    let body = std::fs::read(root().join(rel)).ok()?;
    let content_type = match rel.rsplit('.').next().unwrap_or("") {
        "js" | "mjs" => "text/javascript",
        "css" => "text/css",
        "json" => "application/json",
        "html" | "htm" => "text/html",
        "txt" => "text/plain",
        _ => "application/octet-stream",
    };
    Some((content_type.to_owned(), body))
}

/// What a page gave.
#[derive(Debug, Default, PartialEq, Eq)]
struct Outcome {
    pass: usize,
    fail: usize,
    timeout: usize,
    notrun: usize,
    harness: String,
    /// The subtests that did not pass, and why.
    details: Vec<String>,
}

impl Outcome {
    fn line(&self, rel: &str) -> String {
        format!(
            "{} {} {} {} {} {rel}",
            self.pass, self.fail, self.timeout, self.notrun, self.harness
        )
    }

    fn passed(&self) -> bool {
        self.harness == "OK" && self.fail == 0 && self.timeout == 0 && self.notrun == 0
    }
}

fn limits() -> Limits {
    Limits {
        heap_bytes: 512 << 20,
        value_stack_bytes: 8 << 20,
        ..Limits::unlimited()
    }
}

/// Answers every request the page made, until it asks for no more.
fn answer(page: &mut Page) -> Result<()> {
    for _ in 0..200 {
        let requests = page.take_requests()?;
        if requests.is_empty() {
            return Ok(());
        }
        for r in requests {
            let response = match serve(&r.url) {
                Some((content_type, body)) => Ok(Response {
                    url: None,
                    ok: true,
                    content_type: content_type.into_bytes(),
                    body,
                }),
                None => Ok(Response {
                    url: None,
                    ok: false,
                    content_type: Vec::new(),
                    body: Vec::new(),
                }),
            };
            let _: Progress = page.fetched(r.id, response)?;
        }
    }
    Ok(())
}

/// The runner's global `__clazel_results`, as text.
fn results(page: &mut Page) -> Result<(bool, String)> {
    let realm = page.realm().clone();
    page.runtime().scope(|scope| {
        let g = scope.global(&realm)?;
        let done = scope.get(g, Key::Str("__clazel_done"))?;
        let done = scope.to_boolean(done);
        let v = scope.get(g, Key::Str("__clazel_results"))?;
        let s = scope.to_string(v)?;
        Ok((done, scope.string_to_string_lossy(s)?))
    })
}

fn run_page(rel: &str) -> Outcome {
    match try_run_page(rel) {
        Ok(o) => o,
        Err(e) => Outcome {
            harness: "NONE".to_owned(),
            details: vec![format!("the page stopped: {e}")],
            ..Outcome::default()
        },
    }
}

fn try_run_page(rel: &str) -> Result<Outcome> {
    let text = std::fs::read_to_string(root().join(rel)).unwrap_or_default();
    let html = page_html(rel, &text);
    let url = format!("{ORIGIN}/{rel}");
    let input: Vec<u32> = html.chars().map(u32::from).collect();
    let cps: Vec<u32> = url.chars().map(u32::from).collect();
    let (parsed, _) = parse_real(&NoEnc, &input, cps, true, false);
    let clock = TestClock(Arc::new(Mutex::new(1_000_000)));
    let mut page = Page::for_document(
        DocumentOptions {
            url,
            encoding: Encoding::Utf8,
            limits: limits(),
            clock: Box::new(clock.clone()),
            hooks: Box::new(NoHooks),
        },
        parsed.arena,
    )?;
    // A page that never returns to its event loop is stopped after 30 s of
    // the runner's time (it is then the page stopping, with the reason).
    let terminator = page.runtime().terminator();
    let finished = Arc::new(AtomicBool::new(false));
    let watch = Arc::clone(&finished);
    let watchdog = std::thread::spawn(move || {
        for _ in 0..300 {
            std::thread::sleep(std::time::Duration::from_millis(100));
            if watch.load(Ordering::Relaxed) {
                return;
            }
        }
        terminator.terminate();
    });
    let outcome = drive(&mut page, &clock);
    finished.store(true, Ordering::Relaxed);
    let _ = watchdog.join();
    outcome
}

fn drive(page: &mut Page, clock: &TestClock) -> Result<Outcome> {
    page.run()?;
    answer(page)?;
    // Up to 60 s of page time, 10 ms at a time.
    for _ in 0..6_000 {
        if results(page).is_ok_and(|(done, _)| done) {
            break;
        }
        if let Ok(mut t) = clock.0.lock() {
            *t = t.saturating_add(10_000);
        }
        page.run_event_loop()?;
        page.update_the_rendering()?;
        answer(page)?;
    }
    let mut outcome = Outcome {
        harness: "NONE".to_owned(),
        ..Outcome::default()
    };
    let (_, text) = results(page)?;
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let kind = parts.next().unwrap_or("");
        let status = parts.next().unwrap_or("");
        let rest = parts.next().unwrap_or("");
        match (kind, status) {
            ("test", "0") => outcome.pass = outcome.pass.saturating_add(1),
            ("test", s) => {
                match s {
                    "2" => outcome.timeout = outcome.timeout.saturating_add(1),
                    "3" => outcome.notrun = outcome.notrun.saturating_add(1),
                    _ => outcome.fail = outcome.fail.saturating_add(1),
                }
                outcome.details.push(format!("  {rest}"));
            }
            ("harness", s) => {
                outcome.harness = match s {
                    "0" => "OK",
                    "1" => "ERROR",
                    "2" => "TIMEOUT",
                    "3" => "PRECONDITION_FAILED",
                    _ => "NONE",
                }
                .to_owned();
                if s != "0" {
                    outcome.details.push(format!("  harness: {rest}"));
                }
            }
            _ => {}
        }
    }
    for r in page.take_reports()? {
        outcome.details.push(format!("  report: {r:?}"));
    }
    Ok(outcome)
}

#[test]
#[cfg_attr(
    miri,
    ignore = "reads the vendored WPT files, and each page builds every generated WebIDL interface and runs testharness.js (minutes of Miri time each)"
)]
fn wpt_html_through_testharness() {
    let only = std::env::var("CLAZEL_WPT_ONLY").unwrap_or_default();
    let bless = std::env::var("CLAZEL_WPT_HTML_BLESS").is_ok();
    let pages = pages();
    let mut lines = Vec::new();
    let mut pass = 0usize;
    let mut subtests = 0usize;
    let mut problems = Vec::new();
    for rel in &pages {
        if !rel.contains(only.as_str()) {
            continue;
        }
        if std::env::var("CLAZEL_WPT_TRACE").is_ok() {
            eprintln!("running {rel}");
        }
        let o = run_page(rel);
        subtests += o.pass;
        let known = KNOWN.iter().find(|(k, _)| k == rel);
        if o.passed() {
            pass += 1;
            if known.is_some() {
                problems.push(format!("{rel} passes but is listed in KNOWN"));
            }
        } else {
            println!("NOT A PASS {}", o.line(rel));
            for d in &o.details {
                println!("{d}");
            }
            if known.is_none() {
                problems.push(format!("{rel} is not a pass and has no reason in KNOWN"));
            }
        }
        lines.push(o.line(rel));
    }
    for (k, why) in KNOWN {
        println!("  expected failure {k}: {why}");
    }
    let total = lines.len();
    println!("  subtests passed: {subtests}");
    println!(
        "clazel-conformance: suite=\"WPT html/ timers, microtask-queuing, scripting-1 subset (testharness.js)\" pass={pass} xfail={} fail={} total={total}",
        total - pass,
        problems.len()
    );
    if !only.is_empty() {
        return;
    }
    let mut written = lines.join("\n");
    written.push('\n');
    if bless {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/wpt_html_expected.txt");
        let _ = std::fs::write(path, &written);
        return;
    }
    let expected: Vec<&str> = EXPECTED.lines().collect();
    for line in &lines {
        if !expected.contains(&line.as_str()) {
            problems.push(format!("not as expected: {line}"));
        }
    }
    for line in &expected {
        if !lines.iter().any(|l| l == line) {
            problems.push(format!("expected and not seen: {line}"));
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
