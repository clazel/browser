//! `clazel-js-shell`: run Test262 or scripts through `clazel-js`.
//!
//! ```text
//! clazel-js-shell test262 [--root DIR] [--threads N] [--failures N]
//! clazel-js-shell FILE.js ...
//! ```
//!
//! `test262` runs the vendored suite (or the one under `--root`, a directory
//! holding `test/` and `harness/`) and prints its `clazel-conformance:` line,
//! the expected failures by reason and the first failures; it exits 1 if any
//! test failed. Each file is run as a script in a runtime of its own, with
//! `print`; the job queue runs after it, and an uncaught exception is reported
//! and makes the exit status 1.

use std::path::PathBuf;
use std::process::ExitCode;

use clazel_js_shell::test262::{self, Counts, Runner};

/// The suite name of the shell's Test262 line.
const SUITE: &str = "Test262 through clazel-js (clazel-js-shell)";

fn usage() -> ExitCode {
    eprintln!(
        "usage: clazel-js-shell test262 [--root DIR] [--threads N] [--failures N]\n       clazel-js-shell FILE.js ..."
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        None | Some("-h" | "--help") => usage(),
        Some("test262") => run_test262(args.get(1..).unwrap_or_default()),
        Some(_) => run_files(&args),
    }
}

fn run_test262(args: &[String]) -> ExitCode {
    let mut root = test262::default_root();
    let mut threads = std::thread::available_parallelism().map_or(1, usize::from);
    let mut failures = 60usize;
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        let value = it.next();
        match (flag.as_str(), value) {
            ("--root", Some(v)) => root = PathBuf::from(v),
            ("--threads", Some(v)) => match v.parse() {
                Ok(n) => threads = n,
                Err(_) => return usage(),
            },
            ("--failures", Some(v)) => match v.parse() {
                Ok(n) => failures = n,
                Err(_) => return usage(),
            },
            _ => return usage(),
        }
    }
    let runner = match Runner::new(&root) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("clazel-js-shell: {e}");
            return ExitCode::from(2);
        }
    };
    let cases = test262::cases();
    let outcomes = match runner.run_all(cases, threads) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("clazel-js-shell: {e}");
            return ExitCode::from(2);
        }
    };
    let counts = Counts::of(&outcomes);
    println!("{}", counts.line(SUITE, cases.len()));
    print!("{}", test262::report(&outcomes, failures));
    if counts.fail == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn run_files(files: &[String]) -> ExitCode {
    let mut status = ExitCode::SUCCESS;
    for file in files {
        let text = match std::fs::read_to_string(file) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("clazel-js-shell: {file}: {e}");
                return ExitCode::from(2);
            }
        };
        match clazel_js_shell::run_script(file, &text) {
            Ok(printed) => print!("{printed}"),
            Err(e) => {
                eprintln!("{file}: uncaught {e}");
                status = ExitCode::FAILURE;
            }
        }
    }
    status
}
