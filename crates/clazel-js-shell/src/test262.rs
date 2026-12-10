//! Test262 through `clazel-js`'s public API.
//!
//! The suite is every row of the generated Test262 table that
//! `clazel-js-lexer` keeps (`tests/generated/test262.rs`, read here with
//! `include!`), over the files vendored beside it. Each test lands in exactly
//! one class, by the rules of the browser's runner
//! (`clazel-js-builtins/tests/conformance_builtins.rs`), which this module
//! follows step for step so that the two give the same results
//! (`tests/same_as_browser.rs` checks it test by test):
//!
//! - **pass**: it ran in every mode it asks for (sloppy and strict, or the one
//!   its flags name) and finished without throwing, or threw the error type
//!   its `negative:` block names;
//! - **xfail**, an expected failure with a named reason: the test needs
//!   something the engine does not have yet (the reason says what), or it is
//!   listed below with its reason;
//! - **fail**: it ran and went wrong. This must be zero.
//!
//! What is different is only how: every run is a new
//! [`Runtime`] with a [`ShellHost`]; the native harness (`assert`,
//! `assert.sameValue`, `assert.notSameValue`, `assert.throws`, `print`) and
//! `$262` are closures made with [`Scope::function`]; the harness files are
//! compiled with [`Scope::compile_script`] in each runtime; a module test
//! goes through [`Scope::parse_module`], [`Scope::load_requested_modules`],
//! [`Scope::link`] and [`Scope::evaluate_module`], with the jobs run between,
//! and its imports are the vendored files, loaded by [`ShellHost`]'s
//! `load_imported_module`; and a run that
//! goes on too long is stopped by a [`Watchdog`] through the runtime's
//! `Terminator`, where the browser's runner gives the interpreter a step
//! budget. An engine error has no detail beyond the API's
//! [`Error::NotImplemented`] text, so the reasons of some expected failures
//! are worded differently; the classes are the same.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use clazel_js::{
    Args, Callable, Config, Error, Key, Limits, Local, Module, PromiseState, PropertyDescriptor,
    Realm, RealmOptions, Result as JsResult, Runtime, Scope, Script, Source, ValueKind,
};

use crate::host::{ShellHost, file_data};
use crate::watchdog::Watchdog;

/// A test's row in the generated table.
#[derive(Debug)]
pub struct Case {
    /// The test's path under `test/`.
    pub path: &'static str,
    /// Its `flags:` (`onlyStrict`, `noStrict`, `raw`, `async`, `module`, ...).
    pub flags: &'static [&'static str],
    /// Its `features:`.
    pub features: &'static [&'static str],
    /// Its `includes:`, harness files under `harness/`.
    pub includes: &'static [&'static str],
    /// Its `negative:` block: the phase and the error type.
    pub negative: Option<(&'static str, &'static str)>,
    /// Whether the table expects it to run.
    pub expect: Expect,
}

/// Whether the table expects a test to pass, and if not why.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expect {
    /// Run it.
    Run,
    /// An expected failure of the table, with its reason.
    Fail(&'static str),
}

include!("../../clazel-js-lexer/tests/generated/test262.rs");

/// Every row of the generated table.
pub fn cases() -> &'static [Case] {
    TEST262
}

/// The SHA-256 the table records over the vendored files.
pub fn tree_sha256() -> &'static str {
    TREE_SHA256
}

/// The vendored suite: the directory holding `test/` and `harness/`.
pub fn default_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../clazel-js-lexer/tests/data/test262")
}

/// What happened to a test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// It passed.
    Pass,
    /// An expected failure, with its reason.
    Xfail(String),
    /// An unexpected failure, with what happened.
    Fail(String),
}

impl Outcome {
    /// `"pass"`, `"xfail"` or `"fail"`.
    pub fn class(&self) -> &'static str {
        match self {
            Outcome::Pass => "pass",
            Outcome::Xfail(_) => "xfail",
            Outcome::Fail(_) => "fail",
        }
    }
}

/// The limits of each run: those the browser's runner gets from the
/// interpreter's defaults (`clazel-js-vm`'s `Config::default()` and its
/// `DEFAULT_*` constants), so that a test that reaches one reaches it in
/// both. `nesting_depth` is the largest, so that the parser's and
/// `clazel-json`'s own bounds apply, as they do there.
pub const LIMITS: Limits = Limits {
    // 2^24 cells of 64 bytes.
    heap_bytes: 1 << 30,
    // 2^18 slots of 8 bytes.
    value_stack_bytes: 1 << 21,
    native_depth: 32,
    code_bytes: 0,
    regexp_backtrack_entries: 1 << 20,
    nesting_depth: u32::MAX,
};

/// How long one run may take before the watchdog stops it, which is a
/// failure. The browser's runner allows 2,000,000 steps, about a second in
/// an unoptimised build.
pub const TIME_LIMIT: Duration = Duration::from_secs(60);

/// The harness files this runner runs as they are, before a test that
/// includes them: `sta.js` (always), `doneprintHandle.js` (for an `async`
/// test) and the includes of the tests of generators and async functions.
pub const RUN_INCLUDES: [&str; 8] = [
    "sta.js",
    "doneprintHandle.js",
    "asyncHelpers.js",
    "compareArray.js",
    "propertyHelper.js",
    "isConstructor.js",
    "proxyTrapsHelper.js",
    "fnGlobalObject.js",
];

/// The harness files the native harness stands in for.
const NATIVE_INCLUDES: [&str; 2] = ["assert.js", "sta.js"];

/// The members of the real `assert.js` that tests call besides the native
/// ones: `assert.compareArray` and the `assert._isSameValue` it uses, written
/// after `assert.js`'s contract (SameValue of each element, a Test262Error
/// naming both lists otherwise). The browser's runner runs the same text.
const ASSERT_EXTRAS: &str = r#"
assert._isSameValue = function (a, b) {
  if (a === b) return a !== 0 || 1 / a === 1 / b;
  return a !== a && b !== b;
};
assert.compareArray = function (actual, expected, message) {
  message = message === undefined ? '' : String(message);
  var primitive = function (v) { return !v || (typeof v !== 'object' && typeof v !== 'function'); };
  if (primitive(actual)) throw new Test262Error('Actual argument shouldn\'t be primitive. ' + message);
  if (primitive(expected)) throw new Test262Error('Expected argument shouldn\'t be primitive. ' + message);
  if (actual.length === expected.length) {
    var same = true;
    for (var i = 0; i < actual.length; i++) {
      if (!assert._isSameValue(expected[i], actual[i])) { same = false; break; }
    }
    if (same) return;
  }
  var format = function (a) { return '[' + Array.prototype.map.call(a, String).join(', ') + ']'; };
  throw new Test262Error('Actual ' + format(actual) + ' and expected ' + format(expected) + ' should have the same contents. ' + message);
};
"#;

/// The reason of the `JSON.parse` tests that pass a reviver a `context`.
const JSON_PARSE_WITH_SOURCE: &str = "JSON.parse source text access (feature `json-parse-with-source`, standard in Test262's features.txt): the built-in reviver is called with two arguments, not the third `context` argument with `source`";

/// A difference of `%Function.prototype%` that the built-ins list.
const RESTRICTED: &str = "%Function.prototype% is an ordinary object without the `caller` and `arguments` accessors of AddRestrictedFunctionProperties (§10.2.4†), a listed difference of the built-ins";

/// Another listed difference of `%Function.prototype%`.
const NOT_A_FUNCTION: &str = "%Function.prototype% is an ordinary object, not a built-in function that accepts any arguments and returns undefined (§20.2.3†), a listed difference of the built-ins";

/// `Function.prototype.toString` is missing.
const NO_TO_STRING: &str = "`Function.prototype.toString` (§20.2.3.5) is not installed yet, so `Object.prototype.toString` answers for it and throws no TypeError for a `this` that is not callable";

/// A sloppy function's arguments object is not mapped.
const UNMAPPED: &str = "a sloppy function's arguments object has no parameter map (CreateMappedArgumentsObject §10.4.4.7† is not yet mapped, `clazel_js_vm::host`), so `arguments[0] = v` does not change the parameter";

/// Tests that run and give a different result for a known reason of the
/// engine, each with its reason: expected failures. The browser's runner
/// lists the same tests (its `KNOWN_GAPS` and `FUNCTION_PROTOTYPE_GAPS`).
const KNOWN_GAPS: &[(&str, &str)] = &[
    (
        "language/identifier-resolution/assign-to-global-undefined.js",
        "strict assignment to an unresolvable reference throws before the right-hand side runs (§13.15.2 step 1.a, ResolveBinding first); SetGlobal checks when it runs, after it, and the op list has no resolve-first op",
    ),
    (
        "language/expressions/yield/formal-parameters-after-reassignment-non-strict.js",
        UNMAPPED,
    ),
    (
        "language/statements/async-function/evaluation-mapped-arguments.js",
        UNMAPPED,
    ),
    (
        "language/statements/generators/restricted-properties.js",
        RESTRICTED,
    ),
    (
        "built-ins/JSON/parse/reviver-call-args-after-forward-modification.js",
        JSON_PARSE_WITH_SOURCE,
    ),
    (
        "built-ins/JSON/parse/reviver-context-source-array-literal.js",
        JSON_PARSE_WITH_SOURCE,
    ),
    (
        "built-ins/JSON/parse/reviver-context-source-object-literal.js",
        JSON_PARSE_WITH_SOURCE,
    ),
    (
        "built-ins/JSON/parse/reviver-context-source-primitive-literal.js",
        JSON_PARSE_WITH_SOURCE,
    ),
    (
        "built-ins/JSON/parse/reviver-forward-modifies-object.js",
        JSON_PARSE_WITH_SOURCE,
    ),
    ("built-ins/Function/15.3.5-1gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5-2gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-11gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-13gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-15gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-17gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-19gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-1gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-21gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-22gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-23gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-24gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-25gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-26gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-27gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-28gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-29gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-3gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-48gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-50gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-52gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-54gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-5gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-7gs.js", RESTRICTED),
    ("built-ins/Function/15.3.5.4_2-9gs.js", RESTRICTED),
    (
        "built-ins/Function/StrictFunction_restricted-properties.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/S15.3.3.1_A1.js",
        NOT_A_FUNCTION,
    ),
    ("built-ins/Function/prototype/S15.3.4_A1.js", NOT_A_FUNCTION),
    (
        "built-ins/Function/prototype/S15.3.4_A2_T1.js",
        NOT_A_FUNCTION,
    ),
    (
        "built-ins/Function/prototype/S15.3.4_A2_T2.js",
        NOT_A_FUNCTION,
    ),
    (
        "built-ins/Function/prototype/S15.3.4_A2_T3.js",
        NOT_A_FUNCTION,
    ),
    (
        "built-ins/Function/prototype/bind/15.3.4.5-20-2.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/15.3.4.5-20-3.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/15.3.4.5-21-2.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/15.3.4.5-21-3.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/BoundFunction_restricted-properties.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/S15.3.4.5_A1.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/bind/S15.3.4.5_A2.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/caller-arguments/accessor-properties.js",
        RESTRICTED,
    ),
    (
        "built-ins/Function/prototype/toString/S15.3.4.2_A12.js",
        NO_TO_STRING,
    ),
    (
        "built-ins/Function/prototype/toString/S15.3.4.2_A13.js",
        NO_TO_STRING,
    ),
    (
        "built-ins/Function/prototype/toString/S15.3.4.2_A14.js",
        NO_TO_STRING,
    ),
    (
        "built-ins/Function/prototype/toString/S15.3.4.2_A16.js",
        NO_TO_STRING,
    ),
    (
        "built-ins/Function/prototype/toString/proxy-non-callable-throws.js",
        NO_TO_STRING,
    ),
    (
        "built-ins/GeneratorFunction/instance-restricted-properties.js",
        RESTRICTED,
    ),
];

/// Classifies a test that is not run, or `None` if it should be.
pub fn not_run(case: &Case) -> Option<String> {
    if let Some((_, why)) = KNOWN_GAPS.iter().find(|(p, _)| *p == case.path) {
        return Some((*why).to_string());
    }
    if let Expect::Fail(reason) = case.expect {
        return Some(format!("expected failure of the table: {reason}"));
    }
    if matches!(case.negative, Some((phase, _)) if phase == "parse" || phase == "early" || phase == "resolution")
    {
        return Some("negative parse/early test (the parser's evidence, not run)".into());
    }
    if case.path.starts_with("harness/") {
        return Some("test of the real harness files (replaced by the native harness)".into());
    }
    case.includes
        .iter()
        .find(|i| !NATIVE_INCLUDES.contains(i) && !RUN_INCLUDES.contains(i))
        .map(|i| format!("includes {i} (needs built-ins of later groups of 7.9)"))
}

/// One run of a test.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Run {
    /// A script, as it is.
    Sloppy,
    /// A script with a Use Strict Directive put before it.
    Strict,
    /// A module (strict, with no directive prologue to add).
    Module,
}

impl Run {
    /// The word a failure names the run by.
    pub fn name(self) -> &'static str {
        match self {
            Run::Sloppy => "sloppy",
            Run::Strict => "strict",
            Run::Module => "module",
        }
    }
}

/// The runs of a test, as its flags ask.
pub fn runs(case: &Case) -> Vec<Run> {
    let has = |f: &str| case.flags.contains(&f);
    if has("module") {
        vec![Run::Module]
    } else if has("raw") || has("noStrict") {
        vec![Run::Sloppy]
    } else if has("onlyStrict") {
        vec![Run::Strict]
    } else {
        vec![Run::Sloppy, Run::Strict]
    }
}

// -----------------------------------------------------------------------
// The native harness, from public calls
// -----------------------------------------------------------------------

/// Whether `kind` is an object (functions included).
fn is_object(kind: ValueKind) -> bool {
    matches!(kind, ValueKind::Object | ValueKind::Function)
}

/// A string-valued property of an object, or `None` (not an object, not a
/// string, or a getter that threw).
fn string_property(scope: &mut Scope<'_>, object: Local<'_>, name: &str) -> Option<String> {
    if !is_object(scope.kind(object)) {
        return None;
    }
    let v = scope.get(object, Key::from(name)).ok()?;
    if scope.kind(v) != ValueKind::String {
        return None;
    }
    scope.string_to_string_lossy(v).ok()
}

/// A short description of a value, for failure reports: a string's text in
/// quotes, a symbol's descriptive string, an error object's
/// `name: message`, or a primitive's `ToString`.
pub fn describe(scope: &mut Scope<'_>, v: Local<'_>) -> String {
    match scope.kind(v) {
        ValueKind::String => format!("{:?}", scope.string_to_string_lossy(v).unwrap_or_default()),
        ValueKind::Symbol => {
            let d = scope
                .get(v, Key::from("description"))
                .ok()
                .filter(|d| scope.kind(*d) == ValueKind::String)
                .and_then(|d| scope.string_to_string_lossy(d).ok())
                .unwrap_or_default();
            format!("Symbol({d})")
        }
        ValueKind::Object | ValueKind::Function => {
            let name = string_property(scope, v, "name");
            let message = string_property(scope, v, "message");
            match (name, message) {
                (Some(n), Some(m)) => format!("{n}: {m}"),
                (None, Some(m)) => m,
                _ => "[object]".to_string(),
            }
        }
        _ => scope
            .to_string(v)
            .and_then(|s| scope.string_to_string_lossy(s))
            .unwrap_or_default(),
    }
}

/// Defines `name` on `object` as a writable, enumerable, configurable data
/// property.
fn define(scope: &mut Scope<'_>, object: Local<'_>, name: &str, value: Local<'_>) -> JsResult<()> {
    scope.define_property(
        object,
        Key::from(name),
        PropertyDescriptor {
            value: Some(value),
            writable: Some(true),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )
}

/// What a failed assertion throws: an object with `name` `Test262Error` and
/// the message.
fn test262_error(scope: &mut Scope<'_>, msg: &str) -> Error {
    let made = (|| {
        let o = scope.new_object()?;
        let n = scope.string("Test262Error");
        let m = scope.string(msg);
        define(scope, o, "name", n)?;
        define(scope, o, "message", m)?;
        Ok::<Local<'_>, Error>(o)
    })();
    match made {
        Ok(o) => scope.throw(o),
        Err(e) => e,
    }
}

/// The message argument of an assertion, as text.
fn message(scope: &mut Scope<'_>, args: &Args<'_>, index: usize) -> String {
    let v = args.get(index);
    if args.len() > index && scope.kind(v) != ValueKind::Undefined {
        describe(scope, v)
    } else {
        String::new()
    }
}

/// `assert(value, message)`: passes only for `true`.
fn assert_true<'a>(scope: &mut Scope<'a>, args: &Args<'a>) -> JsResult<Local<'a>> {
    if scope.as_boolean(args.get(0)) == Some(true) {
        return Ok(scope.undefined());
    }
    let m = message(scope, args, 1);
    Err(test262_error(
        scope,
        &format!("Expected true but got something else. {m}"),
    ))
}

/// `assert.sameValue(actual, expected, message)`.
fn assert_same_value<'a>(scope: &mut Scope<'a>, args: &Args<'a>) -> JsResult<Local<'a>> {
    let (a, b) = (args.get(0), args.get(1));
    if scope.same_value(a, b) {
        return Ok(scope.undefined());
    }
    let (da, db) = (describe(scope, a), describe(scope, b));
    let m = message(scope, args, 2);
    Err(test262_error(
        scope,
        &format!("Expected SameValue({da}, {db}) to be true. {m}"),
    ))
}

/// `assert.notSameValue(actual, unexpected, message)`.
fn assert_not_same_value<'a>(scope: &mut Scope<'a>, args: &Args<'a>) -> JsResult<Local<'a>> {
    let (a, b) = (args.get(0), args.get(1));
    if !scope.same_value(a, b) {
        return Ok(scope.undefined());
    }
    let da = describe(scope, a);
    let m = message(scope, args, 2);
    Err(test262_error(
        scope,
        &format!("Expected SameValue({da}, {da}) to be false. {m}"),
    ))
}

/// `assert.throws(constructor, f, message)`: `f()` must throw, and what it
/// throws must have `constructor` as its `constructor` (as `assert.js`
/// compares, `thrown.constructor !== expectedErrorConstructor`).
fn assert_throws<'a>(scope: &mut Scope<'a>, args: &Args<'a>) -> JsResult<Local<'a>> {
    let (ctor, f) = (args.get(0), args.get(1));
    let undefined = scope.undefined();
    match scope.call(f, undefined, &[]) {
        Ok(_) => Err(test262_error(
            scope,
            "Expected an exception, but none was thrown",
        )),
        Err(Error::Thrown(exception)) => {
            let e = scope.exception_value(&exception)?;
            let got = if is_object(scope.kind(e)) {
                scope.get(e, Key::from("constructor"))?
            } else {
                undefined
            };
            if scope.kind(ctor) != ValueKind::Undefined && scope.strict_equals(got, ctor) {
                Ok(undefined)
            } else {
                let d = describe(scope, e);
                Err(test262_error(
                    scope,
                    &format!("Expected a different error, got {d}"),
                ))
            }
        }
        Err(other) => Err(other),
    }
}

/// The shell's `print(value)`: `ToString` of the value, appended to what the
/// [`ShellHost`] printed, with a newline.
pub fn print_function<'s>(scope: &mut Scope<'s>) -> JsResult<Local<'s>> {
    scope.function("print", 1, Callable::Function, |scope, args| {
        let line = if args.is_empty() {
            String::new()
        } else {
            let s = scope.to_string(args.get(0))?;
            scope.string_to_string_lossy(s)?
        };
        scope.host_mut::<ShellHost>()?.print(&line);
        Ok(scope.undefined())
    })
}

/// Test262's `$262` for `realm` (INTERPRETING.md), from public calls:
/// `global`; `gc()` is [`Scope::gc`]; `createRealm()` is
/// [`Scope::create_realm`] and returns the new realm's `$262`;
/// `evalScript(text)` is [`Scope::eval_script`] in `realm`;
/// `detachArrayBuffer(buffer)` is [`Scope::detach_array_buffer`]. `agent` is
/// not there (the API has no agents; the README's open questions).
pub fn dollar_262<'s>(scope: &mut Scope<'s>, realm: &Realm) -> JsResult<Local<'s>> {
    let host = scope.new_object()?;
    let global = scope.global(realm)?;
    define(scope, host, "global", global)?;
    let gc = scope.function("gc", 0, Callable::Function, |scope, _| {
        scope.gc()?;
        Ok(scope.undefined())
    })?;
    define(scope, host, "gc", gc)?;
    let create_realm = scope.function("createRealm", 0, Callable::Function, |scope, _| {
        let made = scope.create_realm(RealmOptions::default())?;
        let inner = dollar_262(scope, &made)?;
        let global = scope.global(&made)?;
        define(scope, global, "$262", inner)?;
        Ok(inner)
    })?;
    define(scope, host, "createRealm", create_realm)?;
    let own = realm.clone();
    let eval_script = scope.function("evalScript", 1, Callable::Function, move |scope, args| {
        let text = scope.to_string(args.get(0))?;
        let text = scope.string_to_string_lossy(text)?;
        scope.eval_script(&own, Source::new("$262.evalScript", &text))
    })?;
    define(scope, host, "evalScript", eval_script)?;
    let detach = scope.function("detachArrayBuffer", 1, Callable::Function, |scope, args| {
        let key = if args.len() > 1 {
            Some(args.get(1))
        } else {
            None
        };
        scope.detach_array_buffer(args.get(0), key)?;
        Ok(scope.undefined())
    })?;
    define(scope, host, "detachArrayBuffer", detach)?;
    Ok(host)
}

/// The harness files of [`RUN_INCLUDES`], read once.
#[derive(Debug)]
struct HarnessFiles {
    texts: Vec<(&'static str, String)>,
}

impl HarnessFiles {
    fn read(root: &Path) -> Result<HarnessFiles, String> {
        let mut texts = Vec::new();
        for name in RUN_INCLUDES {
            let path = root.join("harness").join(name);
            let text =
                std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            texts.push((name, text));
        }
        Ok(HarnessFiles { texts })
    }

    /// Runs the harness file `name` in `realm`.
    fn run(&self, scope: &mut Scope<'_>, realm: &Realm, name: &str) -> JsResult<()> {
        let Some((_, text)) = self.texts.iter().find(|(n, _)| *n == name) else {
            return Err(Error::NotImplemented("a harness file that was not read"));
        };
        scope.eval_script(realm, Source::new(name, text))?;
        Ok(())
    }
}

/// Installs `print`, `assert` (unless `raw`) and `$262`, and runs the real
/// `sta.js` (unless `raw`), `doneprintHandle.js` for an `async` test and the
/// test's includes of [`RUN_INCLUDES`].
fn install_harness(
    scope: &mut Scope<'_>,
    realm: &Realm,
    case: &Case,
    files: &HarnessFiles,
) -> JsResult<()> {
    let raw = case.flags.contains(&"raw");
    let global = scope.global(realm)?;
    let print = print_function(scope)?;
    define(scope, global, "print", print)?;
    if !raw {
        files.run(scope, realm, "sta.js")?;
        let assert = scope.function("assert", 2, Callable::Function, assert_true)?;
        let same = scope.function("sameValue", 3, Callable::Function, assert_same_value)?;
        define(scope, assert, "sameValue", same)?;
        let not_same =
            scope.function("notSameValue", 3, Callable::Function, assert_not_same_value)?;
        define(scope, assert, "notSameValue", not_same)?;
        let throws = scope.function("throws", 3, Callable::Function, assert_throws)?;
        define(scope, assert, "throws", throws)?;
        define(scope, global, "assert", assert)?;
        scope.eval_script(realm, Source::new("assert-extras.js", ASSERT_EXTRAS))?;
    }
    let host = dollar_262(scope, realm)?;
    define(scope, global, "$262", host)?;
    if raw {
        return Ok(());
    }
    if case.flags.contains(&"async") {
        files.run(scope, realm, "doneprintHandle.js")?;
    }
    for name in RUN_INCLUDES {
        if case.includes.contains(&name) && name != "sta.js" && name != "doneprintHandle.js" {
            files.run(scope, realm, name)?;
        }
    }
    Ok(())
}

// -----------------------------------------------------------------------
// Running and classifying
// -----------------------------------------------------------------------

/// The text of a thrown value's `name` and `message`, if it is an object.
/// An error made by `new Test262Error` has no own `name`: its constructor's
/// name stands for it.
fn thrown(scope: &mut Scope<'_>, v: Local<'_>) -> (Option<String>, Option<String>) {
    if !is_object(scope.kind(v)) {
        return (None, None);
    }
    let name = string_property(scope, v, "name").or_else(|| {
        let c = scope.get(v, Key::from("constructor")).ok()?;
        string_property(scope, c, "name")
    });
    let msg = string_property(scope, v, "message");
    (name, msg)
}

/// Classifies a thrown error by its `name` and `message` (`described` is how
/// a failure reports it). The browser's runner's rules, in its order.
fn classify(
    name: Option<&str>,
    msg: Option<&str>,
    negative: Option<(&str, &str)>,
    described: String,
) -> Outcome {
    if let Some((_, ty)) = negative
        && name == Some(ty)
    {
        return Outcome::Pass;
    }
    let missing = |var: &str| Outcome::Xfail(format!("global {var} is missing (a built-in, 7.9)"));
    if name == Some("ReferenceError")
        && let Some(var) = msg.and_then(|m| m.strip_suffix(" is not defined"))
    {
        return missing(var);
    }
    // `assert.throws` reports a missing global inside its own error
    // ("Expected a different error, got ReferenceError: eval is not
    // defined"), and so do tests that catch the error and throw their own
    // Test262Error with it in the message.
    if name == Some("Test262Error")
        && let Some((_, got)) = msg.and_then(|m| m.rsplit_once("ReferenceError: "))
        && let Some(var) = got.strip_suffix(" is not defined")
    {
        return missing(var);
    }
    if name == Some("Test262Error")
        && let Some((_, got)) = msg.and_then(|m| m.split_once("Actual: ReferenceError: "))
        && let Some(var) = got.strip_suffix(" is not defined")
    {
        return missing(var);
    }
    if name == Some("TypeError") && msg == Some("undefined is not a function") {
        return Outcome::Xfail(
            "calls a method that is not there (a built-in of 7.9: Function.prototype.call, Object.prototype.toString, ...)"
                .into(),
        );
    }
    match negative {
        Some((_, ty)) => Outcome::Fail(format!("expected {ty}, got {described}")),
        None => Outcome::Fail(described),
    }
}

/// What a test compiles to.
enum Compiled {
    Script(Script),
    Module(Module),
}

/// Runs the jobs, then `Err` of a rejected promise's reason.
fn settled(scope: &mut Scope<'_>, promise: Local<'_>) -> JsResult<()> {
    scope.run_jobs()?;
    match scope.promise_state(promise)? {
        PromiseState::Fulfilled(_) => Ok(()),
        PromiseState::Rejected(reason) => Err(scope.throw(reason)),
        PromiseState::Pending => Err(Error::WrongType("a module promise that settles")),
    }
}

/// LoadRequestedModules, Link and Evaluate of the test's module, with the
/// jobs run between, as a host does.
fn run_module(scope: &mut Scope<'_>, module: &Module) -> JsResult<()> {
    let loaded = scope.load_requested_modules(module)?;
    settled(scope, loaded)?;
    scope.link(module)?;
    let evaluated = scope.evaluate_module(module)?;
    settled(scope, evaluated)
}

/// A Test262 runner over the vendored files under one root.
#[derive(Debug)]
pub struct Runner {
    root: PathBuf,
    files: HarnessFiles,
    time_limit: Duration,
}

impl Runner {
    /// A runner over `root` (the directory holding `test/` and `harness/`),
    /// with the harness files read now.
    pub fn new(root: &Path) -> Result<Runner, String> {
        Ok(Runner {
            root: root.to_path_buf(),
            files: HarnessFiles::read(root)?,
            time_limit: TIME_LIMIT,
        })
    }

    /// The same runner with another limit on each run's time.
    pub fn with_time_limit(mut self, limit: Duration) -> Runner {
        self.time_limit = limit;
        self
    }

    /// Runs one test in every mode it asks for, each in a new runtime, and
    /// classifies it. `Err` only if its file cannot be read.
    pub fn run_case(&self, case: &Case) -> Result<Outcome, String> {
        if let Some(reason) = not_run(case) {
            return Ok(Outcome::Xfail(reason));
        }
        let path = self.root.join("test").join(case.path);
        let body =
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut worst = Outcome::Pass;
        for run in runs(case) {
            let text = if run == Run::Strict {
                format!("\"use strict\";\n{body}")
            } else {
                body.clone()
            };
            let out = self.run_one(case, run, &path, &text);
            let mode = run.name();
            worst = match (worst, out) {
                (Outcome::Fail(m), _) => Outcome::Fail(m),
                (_, Outcome::Fail(m)) => Outcome::Fail(format!("{mode}: {m}")),
                (Outcome::Xfail(m), _) => Outcome::Xfail(m),
                (_, Outcome::Xfail(m)) => Outcome::Xfail(m),
                (Outcome::Pass, Outcome::Pass) => Outcome::Pass,
            };
        }
        Ok(worst)
    }

    /// One run: a new runtime and realm, the test compiled, the harness
    /// installed, the test run (and for an `async` test the job queue), all
    /// under a watchdog.
    fn run_one(&self, case: &Case, run: Run, path: &Path, text: &str) -> Outcome {
        let mut rt = match Runtime::new(Config::new(LIMITS), ShellHost::new()) {
            Ok(rt) => rt,
            Err(e) => return Outcome::Fail(format!("could not make a runtime: {e}")),
        };
        let watchdog = Watchdog::start(rt.terminator(), self.time_limit);
        let outcome = rt.scope(|scope| self.run_in(scope, case, run, path, text));
        let fired = watchdog.stop();
        match outcome {
            Outcome::Fail(m) if fired => Outcome::Fail(format!(
                "stopped by the watchdog after {:?}: {m}",
                self.time_limit
            )),
            other => other,
        }
    }

    fn run_in(
        &self,
        scope: &mut Scope<'_>,
        case: &Case,
        run: Run,
        path: &Path,
        text: &str,
    ) -> Outcome {
        let realm = match scope.create_realm(RealmOptions::default()) {
            Ok(realm) => realm,
            Err(e) => return Outcome::Fail(format!("create_realm: {e}")),
        };
        // The test is compiled before the harness runs, as the browser's
        // runner compiles it before it makes its VM.
        let compiled = if run == Run::Module {
            let source = Source::new(case.path, text).with_host_defined(file_data(path));
            scope.parse_module(&realm, source).map(Compiled::Module)
        } else {
            scope
                .compile_script(&realm, Source::new(case.path, text))
                .map(Compiled::Script)
        };
        let compiled = match compiled {
            Ok(compiled) => compiled,
            Err(Error::Thrown(_)) => return Outcome::Fail("does not parse".into()),
            Err(Error::NotImplemented(feature)) => {
                return Outcome::Xfail(format!("the compiler does not yet compile {feature}"));
            }
            Err(e) => return Outcome::Fail(format!("compile error: {e}")),
        };
        if let Err(e) = install_harness(scope, &realm, case, &self.files) {
            return match e {
                Error::Thrown(exception) => {
                    let d = match scope.exception_value(&exception) {
                        Ok(v) => describe(scope, v),
                        Err(e) => e.to_string(),
                    };
                    Outcome::Fail(format!("harness: {d}"))
                }
                Error::NotImplemented(what) => Outcome::Xfail(format!(
                    "the VM does not yet implement {what} (in a harness file)"
                )),
                other => Outcome::Fail(format!("harness: {other}")),
            };
        }
        // Imports (a module's, or a script's `import()`) are the vendored
        // files, relative to the test's.
        match scope.host_mut::<ShellHost>() {
            Ok(host) => host.load_files(path, &realm),
            Err(e) => return Outcome::Fail(format!("the host: {e}")),
        }
        let mut result = match compiled {
            Compiled::Script(script) => scope.run_script(&script).map(|_| ()),
            Compiled::Module(module) => {
                if let Ok(host) = scope.host_mut::<ShellHost>() {
                    host.file_module(path, &module);
                }
                run_module(scope, &module)
            }
        };
        let negative = case.negative.filter(|(phase, _)| *phase == "runtime");
        if result.is_ok() && case.flags.contains(&"async") {
            // An `async` test reports through `$DONE` (doneprintHandle.js),
            // from a job: run the job queue to empty, as a host's microtask
            // checkpoint does, then read what it printed.
            if let Err(e) = scope.run_jobs() {
                result = Err(e);
            } else {
                let printed = scope
                    .host_mut::<ShellHost>()
                    .map(|h| h.printed().to_owned())
                    .unwrap_or_default();
                if let Some(rest) = printed
                    .lines()
                    .find_map(|l| l.strip_prefix("Test262:AsyncTestFailure:"))
                {
                    let (name, msg) = rest.split_once(": ").unwrap_or((rest, ""));
                    return classify(Some(name), Some(msg), negative, rest.to_string());
                }
                if !printed.lines().any(|l| l == "Test262:AsyncTestComplete") {
                    return Outcome::Fail("the async test did not call $DONE".into());
                }
            }
        }
        match result {
            Ok(()) => match negative {
                None => Outcome::Pass,
                Some((_, ty)) => Outcome::Fail(format!("expected {ty}, nothing was thrown")),
            },
            Err(Error::NotImplemented(what)) => {
                Outcome::Xfail(format!("the VM does not yet implement {what}"))
            }
            Err(Error::Thrown(exception)) => match scope.exception_value(&exception) {
                Ok(v) => {
                    let (name, msg) = thrown(scope, v);
                    let d = describe(scope, v);
                    classify(name.as_deref(), msg.as_deref(), negative, d)
                }
                Err(e) => Outcome::Fail(format!("the exception: {e}")),
            },
            Err(e) => Outcome::Fail(e.to_string()),
        }
    }

    /// Runs every test of `cases` on `threads` threads (at least one), each
    /// thread with a runtime of its own at a time, and gives the outcomes in
    /// the order of `cases`.
    pub fn run_all(
        &self,
        cases: &'static [Case],
        threads: usize,
    ) -> Result<Vec<(&'static Case, Outcome)>, String> {
        let threads = threads.max(1);
        let chunk = cases.len().div_ceil(threads).max(1);
        std::thread::scope(|s| {
            let mut workers = Vec::new();
            for part in cases.chunks(chunk) {
                let worker = std::thread::Builder::new()
                    // The browser's runner runs on a test thread (2 MiB); the
                    // closures here add frames of their own, so give more.
                    .stack_size(16 << 20)
                    .spawn_scoped(s, move || {
                        part.iter()
                            .map(|case| self.run_case(case).map(|o| (case, o)))
                            .collect::<Result<Vec<_>, String>>()
                    })
                    .map_err(|e| format!("could not start a thread: {e}"))?;
                workers.push(worker);
            }
            let mut all = Vec::with_capacity(cases.len());
            for w in workers {
                let part = w
                    .join()
                    .map_err(|_| "a runner thread panicked".to_string())??;
                all.extend(part);
            }
            Ok(all)
        })
    }
}

/// The counts of a run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Counts {
    /// Tests that passed.
    pub pass: usize,
    /// Expected failures.
    pub xfail: usize,
    /// Unexpected failures.
    pub fail: usize,
}

impl Counts {
    /// The counts of `outcomes`.
    pub fn of(outcomes: &[(&'static Case, Outcome)]) -> Counts {
        let mut c = Counts::default();
        for (_, o) in outcomes {
            let n = match o {
                Outcome::Pass => &mut c.pass,
                Outcome::Xfail(_) => &mut c.xfail,
                Outcome::Fail(_) => &mut c.fail,
            };
            *n = n.saturating_add(1);
        }
        c
    }

    /// The `clazel-conformance:` line of these counts for `suite`, over a
    /// suite of `total` tests (xtask/src/conformance.rs's format).
    pub fn line(&self, suite: &str, total: usize) -> String {
        format!(
            "clazel-conformance: suite=\"{suite}\" pass={} xfail={} fail={} total={total}",
            self.pass, self.xfail, self.fail
        )
    }
}

/// A report of a run for people: the expected failures by reason, most
/// frequent first, and the first `max_failures` failures.
pub fn report(outcomes: &[(&'static Case, Outcome)], max_failures: usize) -> String {
    let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, o) in outcomes {
        if let Outcome::Xfail(r) = o {
            let stem = if r.starts_with("global ") {
                "a global that is a built-in is missing (7.9)"
            } else {
                r.as_str()
            };
            let n = reasons.entry(stem).or_insert(0);
            *n = n.saturating_add(1);
        }
    }
    let mut by_count: Vec<_> = reasons.into_iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    let mut out = String::new();
    for (reason, n) in by_count {
        out.push_str(&format!("  expected failure: {n:6}  {reason}\n"));
    }
    for (case, o) in outcomes
        .iter()
        .filter(|(_, o)| matches!(o, Outcome::Fail(_)))
        .take(max_failures)
    {
        if let Outcome::Fail(m) = o {
            out.push_str(&format!("  FAIL {} {:?}: {m}\n", case.path, case.features));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_is_there() {
        assert!(!cases().is_empty());
        assert_eq!(tree_sha256().len(), 64);
    }

    #[test]
    fn classification_follows_the_browser_runner() {
        assert_eq!(
            classify(
                Some("TypeError"),
                None,
                Some(("runtime", "TypeError")),
                String::new()
            ),
            Outcome::Pass
        );
        assert!(matches!(
            classify(Some("ReferenceError"), Some("Proxy is not defined"), None, String::new()),
            Outcome::Xfail(r) if r == "global Proxy is missing (a built-in, 7.9)"
        ));
        assert!(matches!(
            classify(
                Some("Test262Error"),
                Some("boom"),
                None,
                "Test262Error: boom".into()
            ),
            Outcome::Fail(_)
        ));
    }
}
