//! Test262 through `clazel-js`'s public API, as the shell runs it
//! (`clazel_js_shell::test262`, whose module documentation states the
//! classes): every row of `clazel-js-lexer`'s generated table, over the
//! vendored files, on two threads with a runtime each. The counts are in
//! units of tests, not runs.
//!
//! `tests/same_as_browser.rs` checks that every test lands in the class the
//! browser's runner gives it.

use clazel_js_shell::test262::{self, Counts, Runner};

#[test]
#[cfg_attr(miri, ignore = "reads files and runs the whole suite")]
fn test262_through_the_embedding_api() -> Result<(), String> {
    let runner = Runner::new(&test262::default_root())?;
    let cases = test262::cases();
    let outcomes = runner.run_all(cases, 2)?;
    let counts = Counts::of(&outcomes);
    println!(
        "{}",
        counts.line("Test262 through clazel-js (clazel-js-shell)", cases.len())
    );
    print!("{}", test262::report(&outcomes, 60));
    assert_eq!(
        counts
            .pass
            .saturating_add(counts.xfail)
            .saturating_add(counts.fail),
        cases.len()
    );
    assert!(counts.pass > 0);
    assert_eq!(counts.fail, 0, "{} tests failed unexpectedly", counts.fail);
    Ok(())
}
