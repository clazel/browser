//! phase-7.md exit criterion 8: "A `Terminator` stops an endless loop, in the
//! interpreter and in JIT code." This file is the interpreter's half; the
//! JIT's half waits for a `JitMode` that turns the JIT back ends (#311) on
//! through this API, and is the follow-up named in the README
//! ("Limits and the `Terminator`").
//!
//! Each script below never ends on its own. Another thread calls
//! `terminate` once the script is running, and the evaluation must end with
//! `Error::Terminated`: from a plain loop, from inside `try` (whose `catch`
//! and `finally` must not run), from a loop in a function, in a callback a
//! built-in calls, in a generator, in an async function, and in a promise job
//! that `run_jobs` runs. After `clear` the same runtime runs again. A second
//! runtime on another thread keeps running while the first is stopped.
//!
//! Public API only, like `tests/api.rs`.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use clazel_js::{
    Config, DefaultHost, Error, Key, Limits, Realm, RealmOptions, Result, Runtime, Source,
    Terminator,
};

type Test = core::result::Result<(), Error>;

fn runtime() -> Result<(Runtime, Realm)> {
    let mut rt = Runtime::new(Config::new(Limits::recommended()), DefaultHost::new())?;
    let realm = rt.scope(|scope| scope.create_realm(RealmOptions::default()))?;
    Ok((rt, realm))
}

/// Calls `terminate` from another thread after a short wait, so that the
/// script is already in its loop (if it is not yet, the flag is sticky and
/// the loop stops at its first back-edge anyway).
fn stop_soon(terminator: Terminator) -> thread::JoinHandle<()> {
    thread::spawn(move || {
        thread::sleep(Duration::from_millis(20));
        terminator.terminate();
    })
}

/// Evaluates `text` (and, if `jobs`, then runs the job queue) while another
/// thread terminates the runtime; the result must be `Terminated`. Then the
/// flag is cleared and the runtime must still run a script.
fn stops(rt: &mut Runtime, realm: &Realm, text: &str, jobs: bool) -> Test {
    let stopper = stop_soon(rt.terminator());
    let result = rt.scope(|scope| {
        scope.eval_script(realm, Source::new("endless.js", text))?;
        if jobs {
            scope.run_jobs()?;
        }
        Ok::<(), Error>(())
    });
    let _ = stopper.join();
    assert!(
        matches!(result, Err(Error::Terminated)),
        "{text}: {result:?}"
    );
    rt.terminator().clear();
    let n = rt.scope(|scope| {
        scope.eval_script(realm, Source::new("after.js", "var after = 6 * 7;"))?;
        let g = scope.global(realm)?;
        let v = scope.get(g, Key::from("after"))?;
        Ok::<_, Error>(scope.as_number(v))
    })?;
    assert_eq!(
        n,
        Some(42.0),
        "{text}: the runtime does not run after clear"
    );
    Ok(())
}

#[test]
#[cfg_attr(
    miri,
    ignore = "waits on another thread's timer; api.rs covers the flag under Miri"
)]
fn a_terminator_stops_endless_loops_in_the_interpreter() -> Test {
    let (mut rt, realm) = runtime()?;
    for text in [
        "while (true) {}",
        "for (;;) {}",
        "do {} while (1);",
        "var i = 0; for (;;) { i = (i + 1) | 0; }",
        "for (var k in { a: 1 }) { for (;;) {} }",
        "function spin() { for (;;) {} } spin();",
        "[1, 2].forEach(function () { for (;;) {} });",
        "function* g() { for (;;) {} } g().next();",
        "outer: for (;;) { for (;;) { continue outer; } }",
    ] {
        stops(&mut rt, &realm, text, false)?;
    }
    Ok(())
}

#[test]
#[cfg_attr(
    miri,
    ignore = "waits on another thread's timer; api.rs covers the flag under Miri"
)]
fn catch_and_finally_do_not_run_after_termination() -> Test {
    let (mut rt, realm) = runtime()?;
    stops(
        &mut rt,
        &realm,
        "var caught = false, finished = false;\n\
         try { for (;;) {} } catch (e) { caught = true; } finally { finished = true; }",
        false,
    )?;
    rt.scope(|scope| {
        let g = scope.global(&realm)?;
        for name in ["caught", "finished"] {
            let v = scope.get(g, Key::from(name))?;
            assert_eq!(scope.as_boolean(v), Some(false), "{name}");
        }
        Ok(())
    })
}

#[test]
#[cfg_attr(
    miri,
    ignore = "waits on another thread's timer; api.rs covers the flag under Miri"
)]
fn a_terminator_stops_loops_in_jobs_and_async_functions() -> Test {
    let (mut rt, realm) = runtime()?;
    stops(
        &mut rt,
        &realm,
        "Promise.resolve().then(function () { for (;;) {} });",
        true,
    )?;
    stops(
        &mut rt,
        &realm,
        "(async function () { await null; for (;;) {} })();",
        true,
    )?;
    stops(
        &mut rt,
        &realm,
        "(async function () { for (;;) {} })();",
        false,
    )
}

#[test]
#[cfg_attr(miri, ignore = "runs two runtimes for a while on two threads")]
fn terminating_one_runtime_leaves_another_running() -> Test {
    // A second runtime counts on its own thread until told to stop through
    // its own Terminator; the first runtime is terminated meanwhile.
    let (mut other, other_realm) = runtime()?;
    let other_stop = other.terminator();
    let started = Arc::new(AtomicBool::new(false));
    let seen = Arc::clone(&started);
    let counter = thread::spawn(move || {
        let result = other.scope(|scope| {
            let g = scope.global(&other_realm)?;
            let flag = scope.function(
                "started",
                0,
                clazel_js::Callable::Function,
                move |scope, _| {
                    seen.store(true, Ordering::SeqCst);
                    Ok(scope.undefined())
                },
            )?;
            scope.set(g, Key::from("started"), flag)?;
            scope.eval_script(
                &other_realm,
                Source::new("count.js", "var n = 0; started(); for (;;) { n = n + 1; }"),
            )?;
            Ok::<(), Error>(())
        });
        other.terminator().clear();
        let n = other.scope(|scope| {
            let g = scope.global(&other_realm)?;
            let v = scope.get(g, Key::from("n"))?;
            Ok::<_, Error>(scope.as_number(v))
        });
        (result, n)
    });
    while !started.load(Ordering::SeqCst) {
        thread::yield_now();
    }
    let (mut rt, realm) = runtime()?;
    stops(&mut rt, &realm, "for (;;) {}", false)?;
    // Stopping the first runtime did not stop the second.
    assert!(!other_stop.is_terminated());
    other_stop.terminate();
    let Ok((result, n)) = counter.join() else {
        return Err(Error::WrongType("the counting thread panicked"));
    };
    assert!(matches!(result, Err(Error::Terminated)), "{result:?}");
    // It counted all along, and reads back after `clear`.
    assert!(n?.is_some_and(|n| n > 0.0));
    Ok(())
}
