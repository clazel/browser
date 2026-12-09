//! Modules through the API: parse, load (the host's
//! `load_imported_module`), link, evaluate, namespaces, `import()`,
//! `import.meta`, top-level `await` and synthetic modules.

use std::collections::HashMap;

use clazel_js::{
    Config, Error, ErrorKind, Exception, Handle, Host, Key, Limits, LoadPayload, Local, Module,
    ModuleRequest, ModuleStatus, PromiseState, Realm, RealmOptions, Referrer, Result, Runtime,
    Scope, Source,
};

type Test = core::result::Result<(), Error>;

/// A host whose modules are fixed texts, each loaded once.
struct Files {
    texts: HashMap<&'static str, &'static str>,
    loaded: HashMap<String, Module>,
}

impl Files {
    fn find(
        &mut self,
        scope: &mut Scope<'_>,
        specifier: &str,
    ) -> Result<core::result::Result<Module, Exception>> {
        if let Some(module) = self.loaded.get(specifier) {
            return Ok(Ok(module.clone()));
        }
        if specifier == "data.json" {
            let realm = scope.current_realm()?;
            let module = scope.new_synthetic_module(&realm, &["default"], |scope, module| {
                let value = scope.number(42.0);
                scope.set_synthetic_export(module, "default", value)
            })?;
            self.loaded.insert(specifier.to_owned(), module.clone());
            return Ok(Ok(module));
        }
        let Some(text) = self.texts.get(specifier).copied() else {
            return Ok(Err(
                scope.new_exception(ErrorKind::TypeError, "no such module")?
            ));
        };
        let realm = scope.current_realm()?;
        let source = Source::new(specifier, text).with_host_defined(Box::new(specifier.to_owned()));
        match scope.parse_module(&realm, source) {
            Ok(module) => {
                self.loaded.insert(specifier.to_owned(), module.clone());
                Ok(Ok(module))
            }
            Err(Error::Thrown(exception)) => Ok(Err(exception)),
            Err(other) => Err(other),
        }
    }
}

impl Host for Files {
    fn random_u64(&mut self) -> u64 {
        4
    }

    fn load_imported_module(
        &mut self,
        scope: &mut Scope<'_>,
        _referrer: Referrer<'_>,
        request: &ModuleRequest,
        payload: LoadPayload,
    ) -> Result<()> {
        let result = self.find(scope, &request.specifier)?;
        scope.finish_loading_imported_module(payload, result)
    }

    fn supported_import_attributes(&self) -> &[&'static str] {
        &["type"]
    }

    fn get_import_meta_properties<'s>(
        &mut self,
        scope: &mut Scope<'s>,
        module: &Module,
    ) -> Result<Vec<(String, Local<'s>)>> {
        let name = scope
            .host_defined(Referrer::Module(module))?
            .and_then(|data| data.downcast_ref::<String>())
            .cloned()
            .unwrap_or_default();
        let url = scope.string(&format!("https://example.test/{name}"));
        Ok(vec![("url".to_owned(), url)])
    }
}

fn runtime(texts: &[(&'static str, &'static str)]) -> Result<(Runtime, Realm)> {
    let host = Files {
        texts: texts.iter().copied().collect(),
        loaded: HashMap::new(),
    };
    let mut rt = Runtime::new(Config::new(Limits::unlimited()), host)?;
    let realm = rt.scope(|scope| scope.create_realm(RealmOptions::default()))?;
    Ok((rt, realm))
}

/// Parses, loads, links and evaluates `main`, runs the jobs, and returns the
/// module and its evaluation promise.
fn run_main(rt: &mut Runtime, realm: &Realm, main: &'static str) -> Result<(Module, Handle)> {
    let module = rt.scope(|scope| scope.parse_module(realm, Source::new("main.js", main)))?;
    let loaded = rt.scope(|scope| {
        assert_eq!(scope.module_status(&module)?, ModuleStatus::New);
        let p = scope.load_requested_modules(&module)?;
        Ok(scope.persist(p))
    })?;
    rt.run_jobs()?;
    let evaluated = rt.scope(|scope| {
        let loaded = scope.local(&loaded)?;
        if let PromiseState::Rejected(e) = scope.promise_state(loaded)? {
            return Err(Error::Thrown(Exception::from_handle(scope.persist(e))));
        }
        scope.link(&module)?;
        let p = scope.evaluate_module(&module)?;
        Ok(scope.persist(p))
    })?;
    rt.run_jobs()?;
    Ok((module, evaluated))
}

fn global_string(rt: &mut Runtime, realm: &Realm, name: &str) -> Result<String> {
    rt.scope(|scope| {
        let global = scope.global(realm)?;
        let v = scope.get(global, Key::from(name))?;
        let s = scope.to_string(v)?;
        scope.string_to_string_lossy(s)
    })
}

fn fulfilled(rt: &mut Runtime, promise: &Handle) -> Result<bool> {
    rt.scope(|scope| {
        let p = scope.local(promise)?;
        Ok(matches!(
            scope.promise_state(p)?,
            PromiseState::Fulfilled(_)
        ))
    })
}

#[test]
fn imports_are_live_bindings() -> Test {
    let (mut rt, realm) = runtime(&[
        (
            "a.js",
            "export let x = 1; export function inc() { x++; } export default 'd';\n\
             export { x as y }; export * from 'b.js';",
        ),
        (
            "b.js",
            "export const z = 'zed'; export default 'not re-exported';",
        ),
    ])?;
    let (module, done) = run_main(
        &mut rt,
        &realm,
        "import d, { x, inc, y, z } from 'a.js';\n\
         import * as ns from 'a.js';\n\
         const before = x; inc();\n\
         globalThis.r = [before, x, y, d, z, ns.x, Object.keys(ns).join()].join();",
    )?;
    assert!(fulfilled(&mut rt, &done)?);
    assert_eq!(
        global_string(&mut rt, &realm, "r")?,
        "1,2,2,d,zed,2,default,inc,x,y,z"
    );
    rt.scope(|scope| {
        assert_eq!(scope.module_status(&module)?, ModuleStatus::Evaluated);
        Ok(())
    })
}

#[test]
fn a_namespace_is_exotic() -> Test {
    let (mut rt, realm) = runtime(&[("a.js", "export let x = 1; export let later;")])?;
    let (_, done) = run_main(
        &mut rt,
        &realm,
        "import * as ns from 'a.js';\n\
         const out = [];\n\
         out.push(Object.prototype.toString.call(ns));\n\
         out.push(Object.getPrototypeOf(ns) === null, Object.isExtensible(ns));\n\
         try { ns.x = 2; out.push('set'); } catch (e) { out.push(e.constructor.name); }\n\
         try { delete ns.x; out.push('deleted'); } catch (e) { out.push(e.constructor.name); }\n\
         out.push('x' in ns, 'q' in ns, delete ns.q);\n\
         const d = Object.getOwnPropertyDescriptor(ns, 'x');\n\
         out.push(d.value, d.writable, d.enumerable, d.configurable);\n\
         out.push(Reflect.defineProperty(ns, 'x', { value: 1 }), Reflect.defineProperty(ns, 'x', { value: 2 }));\n\
         globalThis.r = out.join();",
    )?;
    assert!(fulfilled(&mut rt, &done)?);
    assert_eq!(
        global_string(&mut rt, &realm, "r")?,
        "[object Module],true,false,TypeError,TypeError,true,false,true,1,true,true,false,true,false"
    );
    Ok(())
}

#[test]
fn cycles_and_their_temporal_dead_zone() -> Test {
    let (mut rt, realm) = runtime(&[
        (
            "a.js",
            "import { b } from 'b.js'; export const a = 'A'; globalThis.seen = b;",
        ),
        (
            "b.js",
            "import { a } from 'a.js'; export const b = 'B';\n\
             try { a; globalThis.tdz = 'no'; } catch (e) { globalThis.tdz = e.constructor.name; }\n\
             export function readA() { return a; }",
        ),
    ])?;
    let (_, done) = run_main(
        &mut rt,
        &realm,
        "import { a } from 'a.js'; import { readA } from 'b.js'; globalThis.r = a + readA();",
    )?;
    assert!(fulfilled(&mut rt, &done)?);
    assert_eq!(global_string(&mut rt, &realm, "tdz")?, "ReferenceError");
    assert_eq!(global_string(&mut rt, &realm, "seen")?, "B");
    assert_eq!(global_string(&mut rt, &realm, "r")?, "AA");
    Ok(())
}

#[test]
fn top_level_await_orders_evaluation() -> Test {
    let (mut rt, realm) = runtime(&[
        (
            "slow.js",
            "globalThis.log = ['slow start']; await null; log.push('slow end'); export const v = 1;",
        ),
        ("fast.js", "log.push('fast'); export const w = 2;"),
    ])?;
    let (module, done) = run_main(
        &mut rt,
        &realm,
        "import { v } from 'slow.js'; import { w } from 'fast.js';\n\
         log.push('main ' + (v + w)); await 0; log.push('main end');",
    )?;
    assert!(fulfilled(&mut rt, &done)?);
    // fast.js waits for nothing, so it runs while slow.js is suspended
    // (InnerModuleEvaluation step 13); main waits for both (step 12).
    assert_eq!(
        global_string(&mut rt, &realm, "log")?,
        "slow start,fast,slow end,main 3,main end"
    );
    rt.scope(|scope| {
        assert_eq!(scope.module_status(&module)?, ModuleStatus::Evaluated);
        Ok(())
    })
}

#[test]
fn errors_link_and_evaluation() -> Test {
    let (mut rt, realm) = runtime(&[
        ("a.js", "export const x = 1;"),
        ("throws.js", "throw new RangeError('boom');"),
    ])?;
    // A missing export is a SyntaxError from Link.
    match run_main(&mut rt, &realm, "import { nope } from 'a.js';") {
        Err(Error::Thrown(e)) => {
            let name = rt.scope(|scope| {
                let v = scope.local(e.value())?;
                let c = scope.get(v, Key::from("name"))?;
                scope.string_to_string_lossy(c)
            })?;
            assert_eq!(name, "SyntaxError");
        }
        _ => return Err(Error::WrongType("a link error")),
    }
    // A missing module rejects the load.
    assert!(matches!(
        run_main(&mut rt, &realm, "import 'missing.js';"),
        Err(Error::Thrown(_))
    ));
    // A throw in an import rejects the evaluation promise, every time.
    let (_, done) = run_main(&mut rt, &realm, "import 'throws.js';")?;
    let (_, again) = run_main(&mut rt, &realm, "import 'throws.js';")?;
    for p in [done, again] {
        rt.scope(|scope| {
            let p = scope.local(&p)?;
            match scope.promise_state(p)? {
                PromiseState::Rejected(e) => {
                    let m = scope.get(e, Key::from("message"))?;
                    assert_eq!(scope.string_to_string_lossy(m)?, "boom");
                    Ok(())
                }
                _ => Err(Error::WrongType("a rejected evaluation")),
            }
        })?;
    }
    Ok(())
}

#[test]
fn dynamic_import_meta_and_synthetic_modules() -> Test {
    let (mut rt, realm) = runtime(&[
        (
            "a.js",
            "export const x = 'ax'; export const url = import.meta.url;",
        ),
        ("attr.js", "export const y = 1;"),
    ])?;
    // `import()` from a classic script.
    rt.scope(|scope| {
        let script = scope.compile_script(
            &realm,
            Source::new(
                "s.js",
                "var out = [];\n\
                 import('a.js').then(function (ns) { out.push(ns.x, ns.url); });\n\
                 import('missing.js').catch(function (e) { out.push(e.constructor.name); });\n\
                 import('attr.js', { with: { type: 'css' } }).then(function (ns) { out.push(ns.y); });\n\
                 import('attr.js', { with: { kind: 'x' } }).catch(function (e) { out.push(e.constructor.name); });",
            ),
        )?;
        scope.run_script(&script).map(|_| ())
    })?;
    rt.run_jobs()?;
    let mut parts: Vec<String> = global_string(&mut rt, &realm, "out")?
        .split(',')
        .map(str::to_owned)
        .collect();
    parts.sort();
    assert_eq!(
        parts,
        [
            "1",
            "SyntaxError",
            "TypeError",
            "ax",
            "https://example.test/a.js"
        ]
    );
    // A synthetic module, imported statically, and `import.meta` in the main
    // module (which the host gave no data, so its url has no name).
    let (_, done) = run_main(
        &mut rt,
        &realm,
        "import n from 'data.json'; import * as ns from 'data.json';\n\
         globalThis.r = [n, ns.default, import.meta === import.meta, import.meta.url].join();",
    )?;
    assert!(fulfilled(&mut rt, &done)?);
    assert_eq!(
        global_string(&mut rt, &realm, "r")?,
        "42,42,true,https://example.test/"
    );
    Ok(())
}
