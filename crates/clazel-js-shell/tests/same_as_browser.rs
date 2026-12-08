//! phase-7.md exit criterion 8, "The engine is a library":
//!
//! - `clazel-js-shell` runs Test262 through `clazel-js`'s public API and
//!   gives the same results as the browser's runner;
//! - two `Runtime`s on two threads in one process run Test262 without
//!   interfering.
//!
//! The browser's runner is `clazel-js-builtins`' own
//! `tests/conformance_builtins.rs`, which drives the interpreter directly.
//! It is compiled here, as it is, as the module `browser` (so its own test
//! runs in this binary too). The one test below runs the whole suite three
//! times at once, on three threads: twice through the shell, each thread
//! making a new `Runtime` for every run of every test, and once through the
//! browser's runner. The shell's two runs must agree on every test, to the
//! reason; the shell and the browser's runner must put every test in the
//! same class (pass, expected failure, failure), and so their
//! `clazel-conformance:` lines must give the same counts. The reasons of
//! some expected failures are worded differently (the API reports an engine
//! gap as `Error::NotImplemented`, without the VM's detail), so only the
//! classes are compared across the two runners.

#[path = "../../clazel-js-builtins/tests/conformance_builtins.rs"]
mod browser;

use std::collections::BTreeMap;

use clazel_js_shell::test262::{self, Counts, Outcome, Runner};

/// The suite name the browser's runner prints.
const BROWSER_SUITE: &str = "Test262 through the interpreter with the first built-ins";

/// The suite name the shell prints.
const SHELL_SUITE: &str = "Test262 through clazel-js (clazel-js-shell)";

/// The class of each test of the table, by the browser's runner: its
/// `test262_through_the_interpreter` loop, outcome for outcome.
fn browser_classes() -> Result<Vec<(&'static str, &'static str)>, String> {
    let root = test262::default_root().join("test");
    let mut out = Vec::new();
    for case in browser::cases() {
        if browser::not_run(case).is_some() {
            out.push((case.path, "xfail"));
            continue;
        }
        let text = std::fs::read_to_string(root.join(case.path))
            .map_err(|e| format!("{}: {e}", case.path))?;
        let body: Vec<u32> = text.chars().map(u32::from).collect();
        let mut worst = "pass";
        for (goal, strict) in browser::runs(case) {
            let mut src: Vec<u32> = Vec::new();
            if strict {
                src.extend("\"use strict\";\n".chars().map(u32::from));
            }
            src.extend(body.iter().copied());
            let class = match browser::run_one(case, &src, goal) {
                browser::Outcome::Pass => "pass",
                browser::Outcome::Xfail(_) => "xfail",
                browser::Outcome::Fail(_) => "fail",
            };
            // As the runner merges its runs: a failure wins, then an
            // expected failure.
            worst = match (worst, class) {
                ("fail", _) | (_, "fail") => "fail",
                ("xfail", _) | (_, "xfail") => "xfail",
                _ => "pass",
            };
        }
        out.push((case.path, worst));
    }
    Ok(out)
}

/// The `clazel-conformance:` line's counts, without the suite name.
fn counts_of(line: &str) -> Option<&str> {
    line.split_once("\" ").map(|(_, counts)| counts)
}

#[test]
#[cfg_attr(miri, ignore = "reads files and runs the whole suite")]
fn the_shell_on_two_threads_gives_the_browser_runners_results() -> Result<(), String> {
    let runner = Runner::new(&test262::default_root())?;
    let cases = test262::cases();
    let (first, second, browser) = std::thread::scope(|s| {
        let shell = || {
            std::thread::Builder::new()
                .stack_size(16 << 20)
                .spawn_scoped(s, || runner.run_all(cases, 1))
                .map_err(|e| format!("could not start a thread: {e}"))
        };
        let (a, b) = (shell()?, shell()?);
        // The browser's runner on this test thread, as its own test runs.
        let browser = browser_classes();
        let join = |h: std::thread::ScopedJoinHandle<'_, Result<_, String>>| {
            h.join()
                .map_err(|_| "a shell thread panicked".to_string())?
        };
        Ok::<_, String>((join(a)?, join(b)?, browser?))
    })?;

    // The two runtimes' threads did not disturb each other: the same outcome
    // for every test, to the reason.
    assert_eq!(first.len(), cases.len());
    let mut differ = Vec::new();
    for ((case, x), (_, y)) in first.iter().zip(&second) {
        if x != y {
            differ.push(format!("{}: {x:?} / {y:?}", case.path));
        }
    }
    assert!(
        differ.is_empty(),
        "the two threads differ on {} tests: {:?}",
        differ.len(),
        differ.get(..differ.len().min(20))
    );

    // The shell and the browser's runner: the same class for every test.
    let shell: BTreeMap<&str, &Outcome> = first.iter().map(|(c, o)| (c.path, o)).collect();
    assert_eq!(browser.len(), shell.len());
    let mut classes = Vec::new();
    for (path, class) in &browser {
        let ours = shell.get(path).map_or("missing", |o| o.class());
        if ours != *class {
            classes.push(format!(
                "{path}: browser {class}, shell {ours} ({:?})",
                shell.get(path)
            ));
        }
    }
    assert!(
        classes.is_empty(),
        "the shell and the browser's runner differ on {} tests: {:?}",
        classes.len(),
        classes.get(..classes.len().min(20))
    );

    // And so their summary lines give the same counts.
    let shell_line = Counts::of(&first).line(SHELL_SUITE, cases.len());
    let mut browser_counts = Counts::default();
    for (_, class) in &browser {
        let n = match *class {
            "pass" => &mut browser_counts.pass,
            "xfail" => &mut browser_counts.xfail,
            _ => &mut browser_counts.fail,
        };
        *n = n.saturating_add(1);
    }
    let browser_line = browser_counts.line(BROWSER_SUITE, browser::cases().len());
    println!("shell:   {shell_line}");
    println!("browser: {browser_line}");
    assert_eq!(counts_of(&shell_line), counts_of(&browser_line));
    assert!(counts_of(&shell_line).is_some());
    Ok(())
}
