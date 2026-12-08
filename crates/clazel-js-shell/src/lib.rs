//! `clazel-js-shell`: a second embedder of Clazel's JavaScript engine.
//!
//! phase-7.md, "The engine as a library": the browser is the engine's first
//! embedder but not a privileged one. This crate is the second, a
//! command-line host in the style of `d8` or `jsc`, and it names one engine
//! crate, `clazel-js`, the embedding API (`cargo xtask check` enforces that
//! through `ENGINE` in `xtask/src/status.rs`). Everything here is built from
//! that API's public calls:
//!
//! - [`ShellHost`], its own [`Host`](clazel_js::Host): the world's answers
//!   (the system clock, UTC, a seeded generator for `Math.random`) and the
//!   text `print` printed.
//! - [`test262`], the Test262 runner: the native harness (`assert`,
//!   `print`) and `$262` (`global`, `gc`, `createRealm`, `evalScript`,
//!   `detachArrayBuffer`) made with [`Scope::function`](clazel_js::Scope::function),
//!   a [`Runtime`](clazel_js::Runtime) per run, and a watchdog per run that
//!   stops it with the runtime's [`Terminator`](clazel_js::Terminator).
//!   It runs the vendored suite of `clazel-js-lexer`'s generated table and
//!   classifies each test as the browser's runner
//!   (`clazel-js-builtins/tests/conformance_builtins.rs`) does, and
//!   `tests/same_as_browser.rs` checks that the two agree on every test.
//! - [`run_script`], what the binary does with a file: run it, then the job
//!   queue, and report an uncaught exception.
//!
//! The binary: `clazel-js-shell test262 [--threads N]` prints the suite's
//! `clazel-conformance:` line; `clazel-js-shell FILE.js ...` runs scripts.
//!
//! Never shipped in the browser. Tier 0: the evidence is the Test262 run.

pub mod host;
pub mod test262;
pub mod watchdog;

pub use host::ShellHost;

use clazel_js::{Config, Error, Key, Limits, RealmOptions, Runtime, Source};

/// Runs `text` as a script named `name` in a fresh runtime with `print`, then
/// runs the job queue to empty. Returns what `print` printed, or a
/// description of the uncaught exception (or engine error) that ended it.
///
/// ```
/// let printed = clazel_js_shell::run_script("hi.js", "print('hi, ' + (6 * 7));");
/// assert_eq!(printed.as_deref(), Ok("hi, 42\n"));
/// let thrown = clazel_js_shell::run_script("oops.js", "null.x;");
/// assert!(thrown.is_err_and(|e| e.starts_with("TypeError")));
/// ```
pub fn run_script(name: &str, text: &str) -> Result<String, String> {
    let mut rt = Runtime::new(Config::new(Limits::recommended()), ShellHost::new())
        .map_err(|e| format!("could not make a runtime: {e}"))?;
    rt.scope(|scope| {
        let ran = (|| {
            let realm = scope.create_realm(RealmOptions::default())?;
            let global = scope.global(&realm)?;
            let print = test262::print_function(scope)?;
            scope.set(global, Key::from("print"), print)?;
            scope.eval_script(&realm, Source::new(name, text))?;
            scope.run_jobs()?;
            Ok::<(), Error>(())
        })();
        match ran {
            Ok(()) => Ok(scope
                .host_mut::<ShellHost>()
                .map(|h| h.printed().to_owned())
                .unwrap_or_default()),
            Err(Error::Thrown(exception)) => Err(match scope.exception_value(&exception) {
                Ok(v) => test262::describe(scope, v),
                Err(e) => e.to_string(),
            }),
            Err(e) => Err(e.to_string()),
        }
    })
}
