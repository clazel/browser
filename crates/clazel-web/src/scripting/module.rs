//! Module scripts (HTML §8.1.4†, "Fetching scripts" and "Creating scripts"
//! for module scripts; §8.1.5† "HostLoadImportedModule"; ECMA-262 §16.2.1.5†
//! for the module record's Load, Link and Evaluate, which are the engine's).
//!
//! <https://html.spec.whatwg.org/multipage/webappapis.html#fetch-an-external-module-script-graph>,
//! <https://html.spec.whatwg.org/multipage/webappapis.html#fetch-a-single-module-script>,
//! <https://html.spec.whatwg.org/multipage/webappapis.html#creating-a-javascript-module-script>,
//! <https://html.spec.whatwg.org/multipage/webappapis.html#run-a-module-script>,
//! <https://html.spec.whatwg.org/multipage/webappapis.html#hostloadimportedmodule>.
//!
//! The HTML half is here: the module map, fetching a single module script
//! (with its MIME type check), resolving a specifier,
//! HostLoadImportedModule, the descendants' fetch and link, and running a
//! module script with its error reporting. The engine half (ParseModule,
//! LoadRequestedModules, Link, Evaluate with top-level `await`, `import()`)
//! is `clazel-js`'s.
//!
//! Modelling choices (each listed):
//! - **Import maps are Phase 8**: "resolve a module specifier" is "resolve a
//!   URL-like module specifier" alone; a bare specifier is a `TypeError`.
//! - **Module types**: only "javascript" (JSON and CSS modules need the
//!   engine's synthetic modules; listed as not yet).
//! - **The module map** is keyed by URL alone, the module type being
//!   "javascript" for every entry.
//! - **"Wait in parallel until that entry's value changes"** (fetch a single
//!   module script, step 5) is a list of waiters on the entry, run when the
//!   fetch completes.
//! - **"Upon fulfillment of loadingPromise"** (fetch the descendants of and
//!   link, step 6) is read from the promise's state: at once when every
//!   import was already in the module map, else after each module fetch
//!   completes ([`answer_waiters`]), since only a finished load can settle
//!   it.

use clazel_js::{
    Callable, Error, ErrorKind, Handle, LoadPayload, Local, Module, ModuleRequest, PromiseState,
    Referrer, Result, Scope, Source,
};

use super::dom;
use super::element::{ScriptError, ScriptResult, mark_as_ready, report};
use super::encodings::is_javascript_response;
use super::state::{
    FetchFor, PageState, PendingImport, Report, Request, RequestKind, Response, realm, state,
};

/// The embedder data a script or module carries (its `Source`'s host
/// data): the base URL that a specifier in it resolves against (HTML's
/// script "base URL").
pub(crate) struct ScriptMeta {
    /// The base URL, serialized.
    pub(crate) base_url: String,
}

/// A module script (HTML §8.1.4.1† "module script").
#[derive(Clone)]
pub(crate) struct ModuleScript {
    /// Its module record; `None` if creating it failed.
    pub(crate) record: Option<Module>,
    /// "error to rethrow".
    pub(crate) error: Option<ScriptError>,
    /// The name reports give.
    pub(crate) name: String,
}

/// A module script waiting in "fetch the descendants of and link" for its
/// loading promise, and the element its onComplete marks as ready.
pub(crate) struct Linking {
    promise: Handle,
    script: ModuleScript,
    /// The element and the document generation it was prepared in.
    el: (usize, u64),
}

/// A module map entry (HTML §8.1.?† "module map").
pub(crate) enum ModuleMapEntry {
    /// "fetching".
    Fetching,
    /// The fetch is done: a module script, or null.
    Done(Option<ModuleScript>),
}

/// HTML "resolve a module specifier" without import maps: "resolve a
/// URL-like module specifier" (step 1: a specifier starting with "/", "./"
/// or "../" is parsed against the base URL; step 2: otherwise it must parse
/// as an absolute URL), or `None` (the caller throws a `TypeError`).
pub(crate) fn resolve_module_specifier(specifier: &str, base: &str) -> Option<String> {
    let base_url = dom::parse_url(&dom::cps(base), None);
    if specifier.starts_with('/') || specifier.starts_with("./") || specifier.starts_with("../") {
        return dom::parse_url(&dom::cps(specifier), base_url.as_ref()).map(|u| dom::serialize(&u));
    }
    dom::parse_url(&dom::cps(specifier), None).map(|u| dom::serialize(&u))
}

/// HTML §8.1.4.3† "create a JavaScript module script" from `source` with
/// `base` as its base URL, named `name` in reports, then (for an inline
/// script, §8.1.4.2† "fetch an inline module script graph" step 3) "fetch
/// the descendants of and link" it, whose onComplete marks `el` as ready.
pub(crate) fn create_module_script(
    scope: &mut Scope<'_>,
    source: &[u32],
    base: &str,
    name: &str,
    el: (usize, u64),
) -> Result<()> {
    let script = create_javascript_module_script(scope, source, base, name)?;
    descendants_and_link(scope, script, el)
}

/// onComplete of a module script element's graph: marks it as ready with
/// `result`, unless the document it was prepared in has gone.
fn complete(
    scope: &mut Scope<'_>,
    (el, prepared_in): (usize, u64),
    result: ScriptResult,
) -> Result<()> {
    if state(scope)?.generation != prepared_in {
        return Ok(());
    }
    mark_as_ready(scope, el, result)
}

/// "Create a JavaScript module script": steps 1 to 7 set up the script,
/// 8. "Let result be ParseModule(source, settings's realm, script)", 9. on
/// errors set its parse error and error to rethrow, 11. else its record.
fn create_javascript_module_script(
    scope: &mut Scope<'_>,
    source: &[u32],
    base: &str,
    name: &str,
) -> Result<ModuleScript> {
    let text = dom::text(source);
    // The realm's bindings, before the first source text is compiled for it.
    super::bound::ensure_bindings(scope)?;
    let realm = realm(scope)?;
    let meta = ScriptMeta {
        base_url: base.to_owned(),
    };
    let parsed = scope.parse_module(
        &realm,
        Source::new(name, &text).with_host_defined(Box::new(meta)),
    );
    Ok(match parsed {
        Ok(record) => ModuleScript {
            record: Some(record),
            error: None,
            name: name.to_owned(),
        },
        Err(Error::Thrown(e)) => ModuleScript {
            record: None,
            error: Some(ScriptError::Thrown(e)),
            name: name.to_owned(),
        },
        Err(e @ (Error::Terminated | Error::OutOfMemory)) => return Err(e),
        Err(other) => ModuleScript {
            record: None,
            error: Some(ScriptError::Engine(other.to_string())),
            name: name.to_owned(),
        },
    })
}

/// HTML §8.1.4.2† "fetch the descendants of and link" `script`, giving the
/// result onComplete would be given. Step 2: a script with no record runs
/// onComplete with itself (its error to rethrow set). Steps 5 to 7:
/// LoadRequestedModules, and on its fulfilment Link; onComplete marks `el`
/// as ready. A loading promise still pending waits in [`Linking`].
fn descendants_and_link(
    scope: &mut Scope<'_>,
    script: ModuleScript,
    el: (usize, u64),
) -> Result<()> {
    let Some(record) = script.record.clone() else {
        let result = no_record(scope, &script)?;
        return complete(scope, el, result);
    };
    // 5. "Let loadingPromise be record.LoadRequestedModules(state)."
    let promise = match scope.load_requested_modules(&record) {
        Ok(promise) => scope.persist(promise),
        Err(e) => {
            let result = engine_null(scope, &script.name, e)?;
            return complete(scope, el, result);
        }
    };
    state(scope)?.linking.push(Linking {
        promise,
        script,
        el,
    });
    settle_linking(scope)
}

/// Steps 6 and 7 of "fetch the descendants of and link" for every waiting
/// script whose loading promise has settled.
fn settle_linking(scope: &mut Scope<'_>) -> Result<()> {
    let waiting = core::mem::take(&mut state(scope)?.linking);
    let mut still = Vec::new();
    for linking in waiting {
        let promise = scope.local(&linking.promise)?;
        match scope.promise_state(promise)? {
            PromiseState::Pending => still.push(linking),
            // 6. "Upon fulfillment of loadingPromise".
            PromiseState::Fulfilled(_) => {
                let result = link(scope, linking.script)?;
                complete(scope, linking.el, result)?;
            }
            // 7. "Upon rejection of loadingPromise: ... run onComplete given
            //    null."
            PromiseState::Rejected(_) => complete(scope, linking.el, ScriptResult::Null)?,
        }
    }
    // Completing a script can run script, which can queue more.
    let st = state(scope)?;
    still.append(&mut st.linking);
    st.linking = still;
    Ok(())
}

/// Step 6: "1. Perform record.Link() ... If this throws an exception, then
/// set result's error to rethrow to that exception. 2. Run onComplete given
/// moduleScript."
fn link(scope: &mut Scope<'_>, script: ModuleScript) -> Result<ScriptResult> {
    let Some(record) = script.record.clone() else {
        return Ok(ScriptResult::Null);
    };
    match scope.link(&record) {
        Ok(()) => Ok(ScriptResult::Module(script)),
        Err(Error::Thrown(e)) => Ok(ScriptResult::Module(ModuleScript {
            error: Some(ScriptError::Thrown(e)),
            ..script
        })),
        Err(e) => engine_null(scope, &script.name, e),
    }
}

/// Step 2 for a script with no record.
fn no_record(scope: &mut Scope<'_>, script: &ModuleScript) -> Result<ScriptResult> {
    {
        // 2. "If record is null, then: set moduleScript's error to rethrow to
        //    moduleScript's parse error; run onComplete given moduleScript."
        // An engine refusal has nothing to rethrow: reported, and the
        // result is null (an `error` event at the element).
        Ok(match &script.error {
            Some(ScriptError::Engine(message)) => {
                state(scope)?.reports.push(Report::Engine {
                    script: script.name.clone(),
                    error: message.clone(),
                });
                ScriptResult::Null
            }
            _ => ScriptResult::Module(script.clone()),
        })
    }
}

/// An engine error where the standard has none: reported, and the result
/// is null. Termination and out of memory pass through.
fn engine_null(scope: &mut Scope<'_>, name: &str, error: Error) -> Result<ScriptResult> {
    match error {
        Error::Terminated | Error::OutOfMemory => Err(error),
        other => {
            state(scope)?.reports.push(Report::Engine {
                script: name.to_owned(),
                error: other.to_string(),
            });
            Ok(ScriptResult::Null)
        }
    }
}

/// HTML §8.1.4.2† "fetch an external module script graph" given `url` for
/// the script element `el`: step 2, "fetch a single module script", whose
/// completion ([`fetched`]) fetches the descendants and links, then marks
/// `el` as ready.
pub(crate) fn fetch_external_module_graph(
    st: &mut PageState,
    el: usize,
    generation: u64,
    url: String,
    parser_inserted: bool,
) {
    st.module_waiters
        .entry(url.clone())
        .or_default()
        .push((el, generation));
    fetch_single_module_script(st, url, parser_inserted);
}

/// "Fetch a single module script", steps 5 to 13, for an entry not yet in
/// the module map: mark it "fetching" and ask the embedder. An entry that
/// is fetching already gains only the waiter its caller added; one that is
/// done is answered by the caller ([`answer_waiters`]).
fn fetch_single_module_script(st: &mut PageState, url: String, parser_inserted: bool) {
    match st.module_map.get(&url) {
        // 5. "If moduleMap[(url, moduleType)] is "fetching", wait".
        Some(ModuleMapEntry::Fetching) => {}
        // 6. "If moduleMap[(url, moduleType)] exists, run onComplete given
        //    moduleMap[(url, moduleType)], and return." The waiters run on
        //    the next call of `answer_waiters`.
        Some(ModuleMapEntry::Done(_)) => {
            st.ready_modules.push(url);
        }
        None => {
            // 7. "Set moduleMap[(url, moduleType)] to "fetching"."
            st.module_map.insert(url.clone(), ModuleMapEntry::Fetching);
            // 8. to 13. The request: destination "script", mode "cors".
            let id = st.next_fetch;
            st.next_fetch = st.next_fetch.saturating_add(1);
            st.fetches.insert(id, FetchFor::Module { url: url.clone() });
            st.outgoing.push(Request {
                id,
                url,
                kind: RequestKind::ModuleScript,
                cors: true,
                parser_inserted,
            });
        }
    }
}

/// "Fetch a single module script" step 13's processResponseConsumeBody for
/// the module map entry `url`: set the entry, then answer everything
/// waiting on it.
pub(crate) fn fetched(
    scope: &mut Scope<'_>,
    url: String,
    response: Option<Response>,
) -> Result<()> {
    let entry = match response {
        // 13.1. "If ... bodyBytes is null or failure; or response's status is
        //       not an ok status, then set moduleMap[(url, moduleType)] to
        //       null, run onComplete given null".
        None => None,
        Some(r) if !r.ok => None,
        Some(r) => {
            // 13.2. "Let mimeType be the result of extracting a MIME type from
            //       response's header list."
            // 13.6.2. "If mimeType is a JavaScript MIME type and moduleType is
            //         "javascript-or-wasm", then set moduleScript to the result
            //         of creating a JavaScript module script given sourceText,
            //         settingsObject, response's URL, and options."
            if is_javascript_response(&r.content_type) {
                // 13.6.1. "Let sourceText be the result of UTF-8 decoding
                //         bodyBytes."
                let source: Vec<u32> = String::from_utf8_lossy(&r.body)
                    .chars()
                    .map(u32::from)
                    .collect();
                let response_url = r.url.clone().unwrap_or_else(|| url.clone());
                Some(create_javascript_module_script(
                    scope,
                    &source,
                    &response_url,
                    &response_url,
                )?)
            } else {
                None
            }
        }
    };
    // 13.7. "Set moduleMap[(url, moduleType)] to moduleScript, and run
    //       onComplete given moduleScript."
    let st = state(scope)?;
    st.module_map
        .insert(url.clone(), ModuleMapEntry::Done(entry));
    st.ready_modules.push(url);
    answer_waiters(scope)
}

/// Runs the onComplete steps of everything waiting on module map entries
/// that are done: script elements (fetch the descendants, link, mark as
/// ready) and the engine's imports (FinishLoadingImportedModule).
pub(crate) fn answer_waiters(scope: &mut Scope<'_>) -> Result<()> {
    loop {
        let st = state(scope)?;
        let Some(url) = st.ready_modules.pop() else {
            // A finished load may have settled a loading promise.
            return settle_linking(scope);
        };
        let script = match st.module_map.get(&url) {
            Some(ModuleMapEntry::Done(s)) => s.clone(),
            _ => continue,
        };
        let elements = st.module_waiters.remove(&url).unwrap_or_default();
        let imports = st.import_waiters.remove(&url).unwrap_or_default();
        let generation = st.generation;
        // The engine's imports first: a script element's graph below may
        // be waiting on them.
        for import in imports {
            finish_import(scope, import.payload, script.as_ref())?;
        }
        for (el, prepared_in) in elements {
            if prepared_in != generation {
                continue;
            }
            // "fetch an external module script graph" step 2: "1. If result is
            // null, run onComplete given null ... 2. Fetch the descendants of
            // and link result".
            match script.clone() {
                None => complete(scope, (el, prepared_in), ScriptResult::Null)?,
                Some(s) => descendants_and_link(scope, s, (el, prepared_in))?,
            }
        }
    }
}

/// HostLoadImportedModule's onSingleFetchComplete (steps 1 to 5):
/// FinishLoadingImportedModule with the module, its parse error, or a new
/// `TypeError` for a fetch that failed.
fn finish_import(
    scope: &mut Scope<'_>,
    payload: LoadPayload,
    script: Option<&ModuleScript>,
) -> Result<()> {
    let completion = match script {
        // 2. "If moduleScript is null, then set completion to ... a new
        //    TypeError".
        None => Err(scope.new_exception(ErrorKind::TypeError, "the module could not be fetched")?),
        // 3. "Otherwise, if moduleScript's parse error is not null, then ...
        //    throw parseError".
        Some(ModuleScript {
            error: Some(ScriptError::Thrown(e)),
            ..
        }) => Err(e.clone()),
        Some(ModuleScript {
            record: Some(record),
            ..
        }) => Ok(record.clone()),
        Some(_) => {
            Err(scope.new_exception(ErrorKind::TypeError, "the module could not be created")?)
        }
    };
    // 5. "Perform FinishLoadingImportedModule(referrer, moduleRequest,
    //    payload, completion)."
    scope.finish_loading_imported_module(payload, completion)
}

/// HTML §8.1.5.?† HostLoadImportedModule(referrer, moduleRequest, loadState,
/// payload), from the engine's hook: resolve the specifier against the
/// referrer's base URL (step 6 and 8), fail with the resolution's
/// `TypeError` (step 9), else fetch a single imported script (step 14) and
/// finish the load when the module map entry is done.
pub(crate) fn host_load_imported_module(
    st: &mut PageState,
    document: &clazel_dom::exec::Arena,
    scope: &mut Scope<'_>,
    referrer: Referrer<'_>,
    request: &ModuleRequest,
    payload: LoadPayload,
) -> Result<()> {
    // 3. to 6. The referencing script's base URL; for a realm (code from
    //    `eval` or `Function`), the settings object's API base URL, which is
    //    the document base URL.
    let base = match scope.host_defined(referrer) {
        Ok(Some(data)) => data
            .downcast_ref::<ScriptMeta>()
            .map(|m| m.base_url.clone()),
        _ => None,
    };
    let base = base
        .or_else(|| dom::document_base_url(st.doc.arena(document)).map(|u| dom::serialize(&u)))
        .unwrap_or_default();
    // 8. "Let url be the result of resolving a module specifier given
    //    referencingScript and moduleRequest.[[Specifier]], catching any
    //    exceptions."
    let Some(url) = resolve_module_specifier(&request.specifier, &base) else {
        // 9. FinishLoadingImportedModule with the resolution error.
        let error = scope.new_exception(
            ErrorKind::TypeError,
            "the module specifier could not be resolved",
        )?;
        return scope.finish_loading_imported_module(payload, Err(error));
    };
    // 14. "Fetch a single imported script": the module map.
    if let Some(ModuleMapEntry::Done(script)) = st.module_map.get(&url) {
        let script = script.clone();
        return finish_import(scope, payload, script.as_ref());
    }
    st.import_waiters
        .entry(url.clone())
        .or_default()
        .push(PendingImport { payload });
    fetch_single_module_script(st, url, false);
    Ok(())
}

/// HTML §8.1.4.4† "run a module script" `script`, with
/// preventErrorReporting false.
pub(crate) fn run_module_script(scope: &mut Scope<'_>, script: &ModuleScript) -> Result<()> {
    let st = state(scope)?;
    st.running = st.running.saturating_add(1);
    // 6. "If script's error to rethrow is not null, then set
    //    evaluationPromise to a promise rejected with script's error to
    //    rethrow." It is reported (step 8) at once.
    let outcome: Result<()> = match (&script.record, &script.error) {
        (_, Some(ScriptError::Thrown(e))) => Err(Error::Thrown(e.clone())),
        (_, Some(ScriptError::Engine(m))) => {
            state(scope)?.reports.push(Report::Engine {
                script: script.name.clone(),
                error: m.clone(),
            });
            Ok(())
        }
        // 7. "Set evaluationPromise to record.Evaluate()." 8. "Upon
        //    rejection of evaluationPromise with reason, report an
        //    exception given by reason": a reaction that reports.
        (Some(record), None) => scope.evaluate_module(record).and_then(|promise| {
            let name = script.name.clone();
            let on_rejected = scope.function("", 1, Callable::Function, move |scope, args| {
                let reason = scope.persist(args.get(0));
                report(
                    scope,
                    &name,
                    Error::Thrown(clazel_js::Exception::from_handle(reason)),
                )?;
                Ok(scope.undefined())
            })?;
            scope
                .promise_then(promise, None, Some(on_rejected))
                .map(|_| ())
        }),
        (None, None) => Ok(()),
    };
    let st = state(scope)?;
    st.running = st.running.saturating_sub(1);
    match outcome {
        Ok(()) => {}
        Err(e @ (Error::Terminated | Error::OutOfMemory)) => return Err(e),
        Err(e) => report(scope, &script.name, e)?,
    }
    // 9. "Clean up after running script with settings."
    super::element::clean_up_after_running_script(scope)
}

/// HTML §8.1.5.?† HostGetImportMetaProperties(moduleRecord): `url`, the
/// module script's base URL serialized, and `resolve`, a function that
/// resolves a module specifier against it (throwing its `TypeError`).
pub(crate) fn import_meta_properties<'s>(
    scope: &mut Scope<'s>,
    module: &Module,
) -> Result<Vec<(String, Local<'s>)>> {
    // 1. "Let moduleScript be moduleRecord.[[HostDefined]]." 3. "Let urlString
    //    be moduleScript's base URL, serialized."
    let base = scope
        .host_defined(Referrer::Module(module))?
        .and_then(|data| data.downcast_ref::<ScriptMeta>())
        .map(|meta| meta.base_url.clone())
        .unwrap_or_default();
    let url = scope.string(&base);
    // 4. "Let steps be the following steps, given the argument specifier:
    //    1. Set specifier to ? ToString(specifier). 2. Let url be the result
    //    of resolving a module specifier given moduleScript and specifier.
    //    3. Return the serialization of url."
    let resolve = scope.function("resolve", 1, Callable::Function, move |scope, args| {
        let specifier = scope.to_string(args.get(0))?;
        let specifier = scope.string_to_string_lossy(specifier)?;
        match resolve_module_specifier(&specifier, &base) {
            Some(url) => Ok(scope.string(&url)),
            None => Err(scope.throw_error(
                ErrorKind::TypeError,
                "the module specifier could not be resolved",
            )),
        }
    })?;
    // 6. "Return « Record { [[Key]]: "url", [[Value]]: urlString }, Record {
    //    [[Key]]: "resolve", [[Value]]: resolveFunction } »."
    Ok(vec![
        ("url".to_owned(), url),
        ("resolve".to_owned(), resolve),
    ])
}
