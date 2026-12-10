//! Compiled code against the interpreter (jit.md J.10, exit criterion 4 in
//! small): each script runs three times, with the JIT off (no tier), on (the
//! tiering thresholds) and forced on (every function at its first op), and
//! the global `r` and the outcome must be the same each time. The forced-on
//! runs must also have entered compiled code.
//!
//! The JIT maps executable memory, so these tests do not run under Miri.
#![cfg(not(miri))]

use clazel_jit::jitrt::{Jit, JitStats, Mode};
use clazel_js_syntax::exec::parse;
use clazel_js_syntax::spec::SourceGoal;
use clazel_js_vm::compile::compile_script;
use clazel_js_vm::interp::{Config, Tier, Vm};
use std::sync::{Arc, Mutex};

/// A tier that shares its JIT with the test, to read the counters after.
#[derive(Debug)]
struct Shared(Arc<Mutex<Jit>>);

impl Tier for Shared {
    fn run(
        &mut self,
        at: clazel_js_vm::interp::TierFrame<'_>,
    ) -> Option<clazel_js_vm::interp::TierRan> {
        match self.0.lock() {
            Ok(mut j) => j.run(at),
            Err(_) => None,
        }
    }
}

/// Runs `src`; the outcome as text (the global `r`, or the abrupt
/// completion) and the JIT's counters.
fn run(src: &str, mode: Option<Mode>) -> Result<(String, JitStats), String> {
    run_with(src, mode, clazel_jit::jitrt::REGION_BYTES)
}

/// As [`run`], with a code region of `bytes`.
fn run_with(src: &str, mode: Option<Mode>, bytes: usize) -> Result<(String, JitStats), String> {
    run_vm(src, mode, bytes, |_| {})
}

/// As [`run_with`], with `setup` applied to the VM before the script runs.
fn run_vm(
    src: &str,
    mode: Option<Mode>,
    bytes: usize,
    setup: impl FnOnce(&mut Vm),
) -> Result<(String, JitStats), String> {
    let c: Vec<u32> = src.chars().map(u32::from).collect();
    let ast = parse(&c, SourceGoal::Script).map_err(|_| format!("does not parse: {src}"))?;
    let p = compile_script(&ast, &c).map_err(|e| format!("{src}: {e}"))?;
    let mut vm = Vm::new(Config::default()).map_err(|e| format!("{e:?}"))?;
    setup(&mut vm);
    let jit = mode.map(|m| Arc::new(Mutex::new(Jit::with_region_bytes(m, bytes))));
    if let Some(j) = &jit {
        vm.set_tier(Some(Box::new(Shared(Arc::clone(j)))));
    }
    let script = vm.load(&p).map_err(|e| format!("{e:?}"))?;
    let out = match vm.run(&script) {
        Err(e) => format!("abrupt {e:?}"),
        Ok(_) => {
            let g = vm.global();
            match vm.get_named(g, "r") {
                Ok(v) => match vm.string_text(v) {
                    Some(t) => format!("string {t:?}"),
                    None => format!("{:?}", v.decode()),
                },
                Err(e) => format!("abrupt reading r: {e:?}"),
            }
        }
    };
    let stats = match jit {
        Some(j) => j.lock().map_err(|_| "poisoned".to_string())?.stats(),
        None => JitStats::default(),
    };
    Ok((out, stats))
}

const PROGRAMS: &[&str] = &[
    // Straight-line int32 arithmetic in a function.
    "function f(a, b) { var c = a + b; var d = c * 3; return d - a; } var r = f(4, 5);",
    // Overflow to a double, and back through the handler.
    "function f(a) { return a + a; } var r = f(0x7fffffff);",
    "function f(a, b) { return a * b; } var r = f(0, -5);",
    // Doubles, strings and objects go through exits.
    "function f(a, b) { return a + b; } var r = f(1.5, 2.25);",
    "function f(a, b) { return a + b; } var r = f('x', 3);",
    // Comparisons and branches.
    "function f(a, b) { if (a < b) { return 1; } else { return 2; } } var r = f(3, 4) * 10 + f(4, 3);",
    "function f(a) { return a === 3 ? 'yes' : 'no'; } var r = f(3) + f(4);",
    // Loops: compiled code takes the back-edges itself.
    "function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + i; } return s; } var r = f(100);",
    "function f(n) { var s = 0; var i = 0; while (i < n) { s = (s ^ (i << 3)) | 1; i = i + 1; } return s; } var r = f(500);",
    // Bitwise ops and shifts, unsigned ones too.
    "function f(a, b) { return ((a & b) | (a ^ b)) >> 1; } var r = f(0x1234, 0x0ff0);",
    "function f(a) { return a >>> 0; } var r = f(-1);",
    "function f(a) { return a >>> 1; } var r = f(-8);",
    // Unary ops.
    "function f(a) { return [-a, ~a, !a, a + 1]; } var o = f(0); var r = o[0] + ':' + o[1] + ':' + o[2] + ':' + o[3];",
    "function f(a) { a++; a--; return -a; } var r = f(-2147483648);",
    // Calls between compiled functions, recursion.
    "function fib(n) { if (n < 2) { return n; } return fib(n - 1) + fib(n - 2); } var r = fib(20);",
    // Exceptions thrown from inside compiled code's exits.
    "function f(a) { if (a > 2) { throw a; } return a; } var r; try { f(1); f(5); } catch (e) { r = e; }",
    // Nullish and undefined jumps.
    "function f(a) { return a ?? 7; } var r = f(undefined) + f(null) + f(1);",
    // Nested loops, `break` and `continue`, a loop whose body exits to a
    // handler each turn, and a loop in the script itself.
    "function f(n) { var s = 0; for (var i = 0; i < n; i++) { for (var j = 0; j < i; j++) { if (j === 5) { continue; } if (j > 20) { break; } s = s + j; } } return s; } var r = f(60);",
    "function f(n) { var s = ''; var i = 0; do { s = s + i; i++; } while (i < n); return s; } var r = f(12);",
    "var r = 0; for (var i = 0; i < 300; i++) { r = r + i; }",
    // Doubles: the f64 fast path of `Add`, `Sub`, `Mul`, `Div`, with NaN,
    // the infinities and the zeros, and mixed int32 and double operands
    // (which exit).
    "function f(a, b) { return [a + b, a - b, a * b, a / b]; } var o = f(0.1, 0.2); var r = o.join(',');",
    "function f(a, b) { return [a + b, a - b, a * b, a / b]; } var o = f(1e308, 1e308); var r = o.join(',');",
    "function f(a, b) { return [a + b, a - b, a * b, a / b]; } var o = f(-0.5, 0.5); var r = o.join(',') + (1 / o[0]) + (1 / (o[2] * 0));",
    "function f(a, b) { return [a + b, a - b, a * b, a / b, a / a]; } var o = f(NaN, Infinity); var r = o.join(',');",
    "function f(a, b) { return [a + b, a - b, a * b, a / b, b / b]; } var o = f(Infinity, -Infinity); var r = o.join(',');",
    "function f(a, b) { return [a + b, a - b, a * b, a / b]; } var o = f(1.5, 2); var r = o.join(',');",
    "function f(a, b) { return [a / b, b / a, -0 / b, a / -0]; } var o = f(3, 0); var r = o.join(',');",
    "function f(n) { var s = 0.5; for (var i = 0; i < n; i++) { s = s * 1.0001 + 0.25 - s / 3.5; } return s; } var r = f(2000);",
    // Many functions and a long body.
    "function g(x) { var a = x + 1; var b = a + 2; var c = b + 3; var d = c + 4; var e = d + 5; return e; } var r = 0; for (var i = 0; i < 200; i++) { r = r + g(i); }",
];

#[test]
fn off_on_and_always_agree() -> Result<(), String> {
    let mut failures = Vec::new();
    let mut entered = 0u64;
    for src in PROGRAMS {
        let (off, _) = run(src, None)?;
        let (on, _) = run(src, Some(Mode::On))?;
        let (always, st) = run(src, Some(Mode::Always))?;
        if off != on || off != always {
            failures.push(format!(
                "{src}\n  off:    {off}\n  on:     {on}\n  always: {always}"
            ));
        }
        if st.faults != 0 || st.invalid != 0 {
            failures.push(format!("{src}: {st:?}"));
        }
        entered = entered.saturating_add(st.entries);
    }
    if entered == 0 {
        failures.push("no compiled code was entered".into());
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("\n"))
    }
}

#[test]
fn compiled_code_runs_ops() -> Result<(), String> {
    let (out, st) = run(
        "function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + i * 2; } return s; } var r = f(1000);",
        Some(Mode::Always),
    )?;
    if out != "Int32(999000)" {
        return Err(format!("wrong result {out}"));
    }
    if st.compiled == 0 || st.back_edges < 999 || st.ops_run == 0 {
        return Err(format!("compiled code did not run the loop: {st:?}"));
    }
    Ok(())
}

/// Property gets and sets through the inline cache run in compiled code: a
/// loop that reads and writes an object's properties stays in one entry
/// (a property op that were a stop would leave compiled code every turn).
#[test]
fn property_access_runs_in_compiled_code() -> Result<(), String> {
    let src = "function f(o, n) { var s = 0; for (var i = 0; i < n; i++) { s = s + o.x; o.y = s; o.x = o.x + 1; } return s + o.y + o.x; } var r = f({x: 3, y: 0}, 3000);";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if st.refused != 0 || st.faults != 0 || st.back_edges < 2990 || st.entries > 20 {
        return Err(format!("the property loop did not run compiled: {st:?}"));
    }
    Ok(())
}

/// Cache misses and the cases the cache must not take go to the handler
/// and give the interpreter's result: changing shapes, values that are not
/// objects, arrays (whose `length` a set must not write as a slot),
/// objects whose slots move as they grow, accessors, frozen objects,
/// prototype properties, and methods.
#[test]
fn property_edge_cases_match_the_interpreter() -> Result<(), String> {
    let progs = [
        "function f(o) { return o.x; } var r = ''; var a = [{x: 1}, {y: 2, x: 3}, {x: 's'}, 5, 'str', {}, [1]]; for (var i = 0; i < 70; i++) { r = r + f(a[i % 7]); }",
        "function f(o) { return o.x; } var r = 0; try { for (var i = 0; i < 30; i++) { r = r + f(i < 20 ? {x: i} : null); } } catch (e) { r = r + ':' + e.name; }",
        "function f(a, v) { a.length = v; a.foo = v; return a.length + a.foo; } var r = 0; for (var i = 0; i < 50; i++) { r = r + f([1, 2, 3], i % 3); }",
        "function f(a) { return a.length; } var r = 0; for (var i = 0; i < 50; i++) { var a = []; a[i] = 1; r = r + f(a); }",
        "function f(o, k) { o.a = k; return o.a + o.p9; } var r = 0; for (var i = 0; i < 100; i++) { var o = {a: 0}; for (var j = 0; j < 10; j++) { o['p' + j] = j; } r = r + f(o, i); }",
        "function f(o, k) { o.a = k; o.b = o.a + 1; return o.b; } var o = {a: 0, b: 0}; var r = 0; for (var i = 0; i < 300; i++) { r = r + f(o, i); if (i === 150) { o.c = 1; delete o.a; } }",
        "var p = { get x() { return 7; } }; function f(o) { return o.x; } var r = 0; for (var i = 0; i < 50; i++) { r = r + f(i % 2 ? Object.create(p) : {x: 1}); }",
        "function f(o) { o.x = 5; return o.x; } var fz = Object.freeze({x: 1}); var r = 0; for (var i = 0; i < 50; i++) { r = r + f(i % 2 ? fz : {x: 2}); }",
        "'use strict'; function f(o) { o.x = 5; return o.x; } var fz = Object.freeze({x: 1}); var r = 0; try { for (var i = 0; i < 50; i++) { r = r + f(i < 40 ? {x: 2} : fz); } } catch (e) { r = r + e.name; }",
        "class P { constructor() { this.a = 1; this.b = 2; } sum() { return this.a + this.b; } } var r = 0; for (var i = 0; i < 100; i++) { var q = new P(); q.a = i; r = r + q.sum(); }",
        "function f(o) { var s = 0; for (var i = 0; i < 100; i++) { s = s + o.v; o.v = o.v * 1.5; } return s; } var r = f({v: 0.5});",
        "var o = {x: 1}; var setter = { set x(v) { this.y = v; } }; function f(o) { o.x = 3; return o.y; } var r = ''; for (var i = 0; i < 20; i++) { r = r + f(i % 2 ? Object.create(setter) : o); }",
    ];
    let mut failures = Vec::new();
    for src in progs {
        let (off, _) = run(src, None)?;
        let (on, _) = run(src, Some(Mode::On))?;
        let (always, st) = run(src, Some(Mode::Always))?;
        if off != on || off != always {
            failures.push(format!(
                "{src}\n  off:    {off}\n  on:     {on}\n  always: {always}"
            ));
        }
        if st.faults != 0 || st.invalid != 0 || st.entries == 0 {
            failures.push(format!("{src}: {st:?}"));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("\n"))
    }
}

/// The double fast path runs in compiled code: a loop of double arithmetic
/// is translated (no function refused) and gives the interpreter's bits.
#[test]
fn double_arithmetic_runs_in_compiled_code() -> Result<(), String> {
    let src = "function f(n) { var s = 0.1; var t = 1.5; for (var i = 0; i < n; i++) { s = s * 0.999 + t / 7.25 - 0.001; t = t - s * 0.5; } return s + t; } var r = f(5000);";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if !off.starts_with("Double") {
        return Err(format!("not a double: {off}"));
    }
    if st.refused != 0 || st.faults != 0 || st.back_edges < 4999 || st.entries > 10 {
        return Err(format!("the double loop did not run compiled: {st:?}"));
    }
    Ok(())
}

/// Mixed int32 and double operands take the fast path, converting the
/// int32: a loop of them runs compiled without leaving to the handler.
#[test]
fn mixed_int_double_arithmetic_runs_in_compiled_code() -> Result<(), String> {
    let src = "function f(n) { var s = 0.5; for (var i = 0; i < n; i++) { s = s + i; s = s * 0.5 - i * 0.25; s = 2 * s + 1; } return s; } var r = f(5000);";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if !off.starts_with("Double") {
        return Err(format!("not a double: {off}"));
    }
    if st.refused != 0 || st.faults != 0 || st.back_edges < 4999 || st.entries > 10 {
        return Err(format!("the mixed loop did not run compiled: {st:?}"));
    }
    Ok(())
}

/// The double fast path's edge cases give the interpreter's bits: a NaN
/// result (made canonical), infinities, `-0`, and int32 and mixed operands,
/// which take the int32 lowering or exit.
#[test]
fn double_edge_cases_match_the_interpreter() -> Result<(), String> {
    let src = "function f(n) { var z = 0.5 - 0.5; var nz = -0.5 * z; var inf = 1.5 / z; var acc = 0; \
               for (var i = 0; i < n; i++) { var a = inf - inf; var b = nz * 2.5; var c = 1.5 / nz; \
               var d = 3 / 2; var e = (i + 0.25) * 2; var g = 7 - 0.5; var h = a + b; \
               acc = acc + (b / -inf) + c / inf + d + e + g + (h === h ? 1 : 0); } \
               return [a, b, c, acc, 1 / b, inf * z]; } var t = f(3000); \
               var r = '' + t[0] + ',' + t[2] + ',' + t[3] + ',' + t[4] + ',' + t[5];";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if st.faults != 0 || st.compiled == 0 {
        return Err(format!("did not run compiled: {st:?}"));
    }
    Ok(())
}

/// A loop longer than one entry's fuel: compiled code stops at the
/// back-edge every `FUEL_PER_ENTRY` turns, the interpreter runs that `Loop`,
/// and the code is entered again.
#[test]
fn a_long_loop_runs_in_compiled_code_across_entries() -> Result<(), String> {
    let src =
        "function f(n) { var i = 0; while (i < n) { i = i + 1; } return i; } var r = f(300000);";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always || off != "Int32(300000)" {
        return Err(format!("off {off}, always {always}"));
    }
    let chunks = 300_000 / clazel_jit::jitrt::FUEL_PER_ENTRY;
    if st.back_edges < 300_000 - chunks - 1 || st.entries < chunks || st.faults != 0 {
        return Err(format!("the loop did not run in compiled code: {st:?}"));
    }
    Ok(())
}

/// The VM's step budget bounds the back-edges compiled code takes exactly as
/// it bounds the interpreter's: the same run ends `Terminated` at the same
/// point, or completes, in every mode.
#[test]
fn the_step_budget_counts_compiled_back_edges() -> Result<(), String> {
    let src = "var r = 0; function f(n) { var i = 0; while (i < n) { i = i + 1; } return i; } \
               r = f(1000); r = f(1000);";
    for budget in [0u64, 1, 999, 1000, 1001, 1500, 2001, 2002, 5000] {
        let set = |vm: &mut Vm| vm.set_budget(budget);
        let (off, _) = run_vm(src, None, clazel_jit::jitrt::REGION_BYTES, set)?;
        for mode in [Mode::On, Mode::Always] {
            let (jit, st) = run_vm(src, Some(mode), clazel_jit::jitrt::REGION_BYTES, set)?;
            if off != jit || st.faults != 0 {
                return Err(format!(
                    "budget {budget}, {mode:?}: off {off}, jit {jit}, {st:?}"
                ));
            }
        }
    }
    Ok(())
}

/// phase-7.md exit criterion 8: a `Terminator` stops an endless loop in JIT
/// code. The loop runs in compiled code (its back-edges are taken there); a
/// watchdog thread sets the flag, and the run ends `Terminated` soon after.
#[test]
fn a_terminator_stops_an_endless_loop_in_compiled_code() -> Result<(), String> {
    let src = "function f() { var i = 0; while (true) { i = (i + 1) | 0; } } f(); var r = 1;";
    let started = std::time::Instant::now();
    let mut watchdog = None;
    let (out, st) = run_vm(
        src,
        Some(Mode::Always),
        clazel_jit::jitrt::REGION_BYTES,
        |vm| {
            let t = vm.terminator();
            watchdog = Some(std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(200));
                t.terminate();
            }));
        },
    )?;
    if let Some(w) = watchdog {
        w.join().map_err(|_| "the watchdog panicked".to_string())?;
    }
    if out != "abrupt Terminated" {
        return Err(format!("not terminated: {out}"));
    }
    if started.elapsed() > std::time::Duration::from_secs(20) {
        return Err(format!("terminated late: {:?}", started.elapsed()));
    }
    if st.back_edges == 0 || st.faults != 0 {
        return Err(format!("the loop did not run in compiled code: {st:?}"));
    }
    Ok(())
}

/// Hostile pages (jit.md J.11): a function past the compiler's size limit
/// stays in the interpreter, and gives the same result.
#[test]
fn a_huge_function_stays_in_the_interpreter() -> Result<(), String> {
    let mut body = String::from("function f(a) { var s = a; ");
    for i in 0..1500 {
        body.push_str(&format!("s = (s + {i}) | 0; "));
    }
    body.push_str("return s; } var r = f(1);");
    let (off, _) = run(&body, None)?;
    let (always, st) = run(&body, Some(Mode::Always))?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if st.refused == 0 {
        return Err(format!("the huge function was compiled: {st:?}"));
    }
    Ok(())
}

/// Hostile pages: a flood of compilations into a small region. The region
/// fills, later functions stay in the interpreter, and nothing changes but
/// speed.
#[test]
fn a_flood_of_compilations_fills_the_region_and_falls_back() -> Result<(), String> {
    let mut src = String::new();
    for i in 0..300 {
        src.push_str(&format!(
            "function g{i}(x) {{ var y = x + {i}; if (y > 10) {{ y = y - 1; }} return y; }} "
        ));
    }
    src.push_str("var r = 0; ");
    for i in 0..300 {
        src.push_str(&format!("r = r + g{i}({i}); "));
    }
    let (off, _) = run(&src, None)?;
    let (always, st) = run_with(&src, Some(Mode::Always), 16 << 10)?;
    if off != always {
        return Err(format!("off {off}, always {always}"));
    }
    if st.full == 0 || st.compiled == 0 {
        return Err(format!("the region did not fill: {st:?}"));
    }
    Ok(())
}

/// Hostile pages: deep recursion through compiled functions ends as the
/// interpreter's does (the frame region's limit is a `RangeError`).
#[test]
fn deep_recursion_ends_as_in_the_interpreter() -> Result<(), String> {
    let src = "function f(n) { return n === 0 ? 0 : 1 + f(n - 1); } \
               var r; try { r = f(1000000); } catch (e) { r = 'caught'; }";
    let (off, _) = run(src, None)?;
    let (always, st) = run(src, Some(Mode::Always))?;
    if off != always || st.faults != 0 {
        return Err(format!("off {off}, always {always}, {st:?}"));
    }
    Ok(())
}

/// Calls from compiled code (`front::callspec`): strict functions call each
/// other, recursively, with fewer arguments than parameters, and through
/// sites whose callee changes; each gives the interpreter's result, and the
/// forced-on run makes calls itself.
#[test]
fn calls_run_in_compiled_code() -> Result<(), String> {
    let progs = [
        "'use strict'; function fib(n) { if (n < 2) { return n; } return fib(n - 1) + fib(n - 2); } var r = fib(18);",
        "'use strict'; function g(a, b, c) { return c === undefined ? a + b : a + b + c; } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + g(i, 1) + g(i, 2, 3); } return s; } var r = f(500);",
        "'use strict'; function a(x) { return x + 1; } function b(x) { return x * 2; } function f(n) { var s = 0; var h = a; for (var i = 0; i < n; i++) { h = (i & 1) ? a : b; s = s + h(i); } return s; } var r = f(300);",
        "'use strict'; var k = (x) => x * 3; function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + k(i); } return s; } var r = f(400);",
        "'use strict'; function g() { return this; } function f() { return [g(), g.call(7)]; } var o = f(); var r = String(o[0]) + o[1];",
        "'use strict'; function g(x) { if (x > 250) { throw x; } return x; } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + g(i); } return s; } var r; try { r = f(300); } catch (e) { r = 'caught ' + e; }",
        "function g(a) { return this === undefined ? 1 : 2; } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + g(i); } return s; } var r = f(100);",
        "'use strict'; function g(a,b,c,d,e,f1,g1,h,i,j,k,l,m,n,o,p,q) { return a + q; } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + g(i); } return s; } var r = String(f(50));",
        // Sloppy functions: no `this` read (compiled calls), then ones whose
        // `this` an arrow, direct eval or `GetThis` observes (coerced).
        "function g(x, y) { return x * 2 + (y === undefined ? 0 : y); } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + g(i) + g(i, 1); } return s; } var r = f(400);",
        "function g() { var h = () => this; return h(); } function f(n) { var c = 0; for (var i = 0; i < n; i++) { if (g() === globalThis) { c++; } } return c; } var r = f(100);",
        "function g() { return eval('this'); } function f(n) { var c = 0; for (var i = 0; i < n; i++) { if (g() === globalThis) { c++; } } return c; } var r = f(50);",
        "function g() { return typeof this; } function f(n) { var s = ''; for (var i = 0; i < n; i++) { s = g.call(i) + g(); } return s; } var r = f(60);",
        "function g(x) { return x + 1; } function f(n) { var s = 0; for (var i = 0; i < n; i++) { s = g.call(i, s); } return s; } var r = f(200);",
    ];
    let mut calls = 0;
    for (k, src) in progs.into_iter().enumerate() {
        let (off, _) = run(src, None)?;
        for mode in [Mode::On, Mode::Always] {
            let (jit, st) = run(src, Some(mode))?;
            if off != jit || st.faults != 0 {
                return Err(format!("{src}\n{mode:?}: off {off}, jit {jit}, {st:?}"));
            }
            if mode == Mode::Always {
                calls += st.calls;
                // The sloppy function that never reads `this` is called
                // from compiled code.
                if k == 8 && st.calls < 400 {
                    return Err(format!("{src}\nonly {} compiled calls", st.calls));
                }
            }
        }
    }
    if calls < 1000 {
        return Err(format!("compiled code made only {calls} calls"));
    }
    Ok(())
}

/// The step budget stops a run at the same op whether a call is made by
/// the interpreter or by compiled code, with back-edges before it.
#[test]
fn the_step_budget_counts_compiled_calls() -> Result<(), String> {
    let src = "'use strict'; var r = 0; function g(x) { return x + 1; } \
               function f(n) { var i = 0; while (i < n) { i = g(i); r = i; } return i; } \
               r = f(300); r = f(300);";
    for budget in [
        0u64, 1, 2, 3, 10, 299, 300, 301, 600, 601, 602, 900, 1203, 1204, 1205, 5000,
    ] {
        let set = |vm: &mut Vm| vm.set_budget(budget);
        let (off, _) = run_vm(src, None, clazel_jit::jitrt::REGION_BYTES, set)?;
        let (off_r, _) = run_vm(
            &format!("{src} "),
            None,
            clazel_jit::jitrt::REGION_BYTES,
            set,
        )?;
        if off != off_r {
            return Err("the interpreter is not deterministic".into());
        }
        for mode in [Mode::On, Mode::Always] {
            let (jit, st) = run_vm(src, Some(mode), clazel_jit::jitrt::REGION_BYTES, set)?;
            if off != jit || st.faults != 0 {
                return Err(format!(
                    "budget {budget}, {mode:?}: off {off}, jit {jit}, {st:?}"
                ));
            }
        }
    }
    Ok(())
}

/// A `Terminator` stops endless mutual recursion that runs through
/// compiled calls (the frames are pushed in the region, so it ends in a
/// `RangeError` if the flag is not seen first; here the loop calls a
/// function each turn and never ends).
#[test]
fn a_terminator_stops_a_loop_of_compiled_calls() -> Result<(), String> {
    let src = "'use strict'; function g(i) { return (i + 1) | 0; } function f() { var i = 0; while (true) { i = g(i); } } f(); var r = 1;";
    let mut watchdog = None;
    let (out, st) = run_vm(
        src,
        Some(Mode::Always),
        clazel_jit::jitrt::REGION_BYTES,
        |vm| {
            let t = vm.terminator();
            watchdog = Some(std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_millis(200));
                t.terminate();
            }));
        },
    )?;
    if let Some(w) = watchdog {
        w.join().map_err(|_| "the watchdog panicked".to_string())?;
    }
    if out != "abrupt Terminated" {
        return Err(format!("not terminated: {out}"));
    }
    if st.calls == 0 || st.faults != 0 {
        return Err(format!("no compiled calls: {st:?}"));
    }
    Ok(())
}
