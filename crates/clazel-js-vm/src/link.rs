//! Module records at run time (phase-7.md item 7.8): loading, linking and
//! evaluating Source Text Module Records and synthetic modules (ECMA-262
//! §16.2.1.5 to §16.2.1.8), module namespace objects (§10.4.6),
//! `import()` (§13.3.10) and `import.meta` (§13.3.12).
//!
//! <https://tc39.es/ecma262/#sec-cyclic-module-records> (section numbers are
//! the 2025 edition's, as read for this item.)
//!
//! A module is a [`ModuleId`], an index into the VM's table. Its static part is
//! the compiler's [`ModuleProgram`]; this file keeps the Cyclic Module
//! Record's dynamic fields ([`ModuleRecord`]) and runs the algorithms with the
//! standard's step numbers.
//!
//! # The host
//!
//! The embedder answers HostLoadImportedModule through [`LoadHook`] and calls
//! [`Vm::finish_loading_imported_module`] with the [`LoadToken`] it was given,
//! at once or later. HostGetImportMetaProperties and HostFinalizeImportMeta
//! are one hook ([`ImportMetaHook`]) that is given the new object. A
//! synthetic module's evaluation steps are the embedder's
//! ([`SyntheticHook`]).
//!
//! # Modelling choices
//!
//! - **The module environment** is an environment cell of
//!   [`ModuleProgram::env_size`] slots, whose parent is `undefined`: a
//!   module's free names are compiled to the global object's lookups, so it
//!   needs no link to the global environment. A function declaration's
//!   closure is made over it at InitializeEnvironment time.
//! - **An import binding** (CreateImportBinding, §9.1.1.5.5) is a slot holding
//!   an internal object (tag [`TAG_IMPORT`]) that names the target module and
//!   the target's slot; [`crate::bytecode::Instr::GetImportBinding`] follows
//!   it, and reading a target binding in its temporal dead zone is a
//!   `ReferenceError` (§9.1.1.5.1 GetBindingValue step 3.b). A namespace
//!   import's slot holds the namespace object itself.
//! - **A namespace object** is an [`crate::heap::ObjKind::Exotic`] object
//!   that this file answers for (§10.4.6) before the embedder's hook is
//!   asked; its exports are resolved once, when it is made
//!   (GetModuleNamespace step 3, whose ResolveExport answers do not change
//!   once the module is linked).
//! - **[[EvaluationError]]** keeps a thrown value only. An uncatchable end
//!   (termination, out of memory) goes straight up and leaves the records as
//!   they are: the runtime is not usable after it.
//! - **GetActiveScriptOrModule** (§9.4.1) is the script or module whose code
//!   the running function belongs to. Eval code and `Function` constructor
//!   code belong to the code that made them (PerformEval step 19,
//!   OrdinaryFunctionCreate's `[[ScriptOrModule]]`).
//! - **Import attributes:** AllImportAttributesSupported (§16.2.1.2 and
//!   §13.3.10.1 step 12) uses the keys [`Vm::set_supported_import_attributes`]
//!   lists.
//! - **[[LoadedModules]]** of a script or a realm is not kept: a classic
//!   script's `import()` asks the host every time, and the host keeps
//!   (referrer, request) → module the same (HostLoadImportedModule's
//!   requirement).

use std::collections::HashMap;

use clazel_js_heap::shape::Attrs;
use clazel_js_heap::string::{JsString, Key};
use clazel_js_heap::symbol as wk;
use clazel_js_heap::value::{Decoded, Value};

use crate::bytecode::Instr;
use crate::exotic::{ExoticAnswer, ExoticOp};
use crate::heap::{Cell, Env, ObjKind};
use crate::interp::{Abrupt, Flow, Script, Vm};
use crate::module::{
    ExportImportName, ImportName, ModuleBindingInit, ModuleProgram, ModuleRequest,
};
use crate::props::PropDesc;

/// A module of the VM's table.
pub type ModuleId = u32;

/// The tag of an import binding's internal object (see the module docs).
pub const TAG_IMPORT: u32 = 0x4801;

/// What asked for an import (GetActiveScriptOrModule's answer, or the module
/// whose static import it is).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Referrer {
    /// A classic script, named by its main function's index (`Script::main`).
    Script(u32),
    /// A module.
    Module(ModuleId),
    /// Neither: the realm.
    Realm,
}

/// The engine's token for one HostLoadImportedModule call, given back to
/// [`Vm::finish_loading_imported_module`] exactly once.
#[derive(Debug, PartialEq, Eq)]
pub struct LoadToken(u32);

/// HostLoadImportedModule(referrer, moduleRequest, hostDefined, payload)
/// (§16.2.1.8): the embedder finds the module and calls
/// [`Vm::finish_loading_imported_module`], now or later.
pub type LoadHook = fn(&mut Vm, Referrer, &ModuleRequest, LoadToken) -> Result<(), Abrupt>;

/// HostGetImportMetaProperties and HostFinalizeImportMeta (§16.2.1.12,
/// §16.2.1.13): the embedder adds the properties of `import.meta` (the
/// object, with a null prototype) of the module.
pub type ImportMetaHook = fn(&mut Vm, ModuleId, Value) -> Result<(), Abrupt>;

/// A synthetic module's evaluation steps: the embedder sets its exports with
/// [`Vm::set_synthetic_export`].
pub type SyntheticHook = fn(&mut Vm, ModuleId) -> Result<(), Abrupt>;

/// `[[Status]]` (§16.2.1.5, Table 45).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// `new`.
    New,
    /// `unlinked`.
    Unlinked,
    /// `linking`.
    Linking,
    /// `linked`.
    Linked,
    /// `evaluating`.
    Evaluating,
    /// `evaluating-async`.
    EvaluatingAsync,
    /// `evaluated`.
    Evaluated,
}

/// What kind of module record.
#[derive(Debug)]
enum Kind {
    /// A Source Text Module Record: the program, and the index its functions
    /// were loaded at.
    Source {
        program: Box<ModuleProgram>,
        base: u32,
    },
    /// A Synthetic Module Record (the export names, in order).
    Synthetic { names: Vec<Vec<u16>> },
}

/// A PromiseCapability Record.
#[derive(Clone, Copy, Debug)]
struct Cap {
    promise: Value,
    resolve: Value,
    reject: Value,
}

/// The dynamic fields of a module record (§16.2.1.5, Table 44).
#[derive(Debug)]
struct ModuleRecord {
    kind: Kind,
    status: Status,
    /// `[[Environment]]`, or `undefined`.
    env: Value,
    /// `[[Namespace]]`, or `undefined`.
    namespace: Value,
    /// `[[LoadedModules]]`, by request index.
    loaded: Vec<Option<ModuleId>>,
    dfs_index: u32,
    dfs_ancestor_index: u32,
    /// `[[EvaluationError]]` (the thrown value).
    evaluation_error: Option<Value>,
    cycle_root: Option<ModuleId>,
    /// `[[AsyncEvaluation]]` with its order (`Some` while true).
    async_order: Option<u64>,
    /// Whether `[[AsyncEvaluationOrder]]` has been set (it stays set, `done`
    /// after the async evaluation ends).
    async_ever: bool,
    pending_async_dependencies: u32,
    async_parent_modules: Vec<ModuleId>,
    top_level_capability: Option<Cap>,
    /// `[[ImportMeta]]`, or `undefined`.
    import_meta: Value,
}

/// A GraphLoadingState Record (§16.2.1.5.1).
#[derive(Debug)]
struct GraphLoading {
    cap: Cap,
    is_loading: bool,
    pending: u32,
    visited: Vec<ModuleId>,
}

/// What a pending HostLoadImportedModule call continues with.
#[derive(Debug)]
enum Payload {
    /// A static import of a graph being loaded.
    Graph(u32),
    /// `import()`: its promise.
    Dynamic(Cap),
}

/// One pending HostLoadImportedModule call.
#[derive(Debug)]
struct Pending {
    referrer: Referrer,
    request_index: Option<u32>,
    payload: Payload,
}

/// The binding an export resolves to (ResolvedBinding Record, §16.2.1.6.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Resolved {
    /// The module's binding in this slot.
    Binding(ModuleId, u32),
    /// The module's namespace (`[[BindingName]]` NAMESPACE).
    Namespace(ModuleId),
}

/// ResolveExport's answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Resolution {
    Found(Resolved),
    Null,
    Ambiguous,
}

/// A namespace's exports (`[[Exports]]`, sorted) and what each resolves to.
type Exports = Vec<(Vec<u16>, Resolved)>;

/// The VM's modules.
#[derive(Debug, Default)]
pub struct Modules {
    records: Vec<ModuleRecord>,
    graphs: Vec<GraphLoading>,
    pending: Vec<Option<Pending>>,
    /// The script or module each loaded function index base belongs to.
    referrers: HashMap<u32, Referrer>,
    /// The namespace objects and their exports.
    namespaces: HashMap<u64, Exports>,
    async_count: u64,
    supported_attributes: Vec<Vec<u16>>,
    load_hook: Option<LoadHook>,
    meta_hook: Option<ImportMetaHook>,
    synthetic_hook: Option<SyntheticHook>,
}

fn int(v: Value) -> Option<u32> {
    match v.decode() {
        Decoded::Int32(i) => u32::try_from(i).ok(),
        _ => None,
    }
}

fn id_value(m: ModuleId) -> Value {
    Value::int32(i32::try_from(m).unwrap_or(i32::MAX))
}

impl Vm {
    // -----------------------------------------------------------------
    // The embedder's side
    // -----------------------------------------------------------------

    /// Sets HostLoadImportedModule.
    pub fn set_load_hook(&mut self, hook: LoadHook) {
        self.modules.load_hook = Some(hook);
    }

    /// Sets HostGetImportMetaProperties and HostFinalizeImportMeta.
    pub fn set_import_meta_hook(&mut self, hook: ImportMetaHook) {
        self.modules.meta_hook = Some(hook);
    }

    /// Sets the evaluation steps of synthetic modules.
    pub fn set_synthetic_hook(&mut self, hook: SyntheticHook) {
        self.modules.synthetic_hook = Some(hook);
    }

    /// HostGetSupportedImportAttributes (§16.2.1.2): the attribute keys the
    /// host understands.
    pub fn set_supported_import_attributes(&mut self, keys: Vec<Vec<u16>>) {
        self.modules.supported_attributes = keys;
    }

    /// Loads a compiled script and records it as a script for
    /// GetActiveScriptOrModule.
    ///
    /// # Errors
    /// As [`Vm::load`].
    pub fn load_script(&mut self, program: &crate::bytecode::Program) -> Result<Script, Abrupt> {
        let base = u32::try_from(self.codes_len()).map_err(|_| Abrupt::OutOfMemory)?;
        let script = self.load(program)?;
        self.modules
            .referrers
            .insert(base, Referrer::Script(script.main));
        Ok(script)
    }

    /// The code loaded at `base` belongs to the running code's script or
    /// module (eval code: PerformEval's new execution context has the
    /// running one's ScriptOrModule).
    pub(crate) fn inherit_referrer(&mut self, base: u32) {
        let r = self.active_referrer();
        if r != Referrer::Realm {
            self.modules.referrers.insert(base, r);
        }
    }

    /// GetActiveScriptOrModule (§9.4.1).
    #[must_use]
    pub fn active_referrer(&self) -> Referrer {
        let base = self.codes.get(self.cur).map(|f| f.base);
        base.and_then(|b| self.modules.referrers.get(&b).copied())
            .unwrap_or(Referrer::Realm)
    }

    /// ParseModule's record (§16.2.1.6.1 step 11): loads `program` and makes
    /// a module of status `new`.
    ///
    /// # Errors
    /// As [`Vm::load`]; [`Abrupt::Internal`] if the record is ill-formed.
    pub fn add_module(&mut self, program: ModuleProgram) -> Result<ModuleId, Abrupt> {
        crate::module::check_module(&program).map_err(Abrupt::Internal)?;
        let base = u32::try_from(self.codes_len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.load(&program.program)?;
        let id = u32::try_from(self.modules.records.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.modules.referrers.insert(base, Referrer::Module(id));
        let n = program.requested_modules.len();
        self.modules.records.push(ModuleRecord::new(
            Kind::Source {
                program: Box::new(program),
                base,
            },
            Status::New,
            n,
        ));
        Ok(id)
    }

    /// CreateSyntheticModule (§16.2.1.8.1†): a module of these exports, linked
    /// on demand, whose evaluation steps are the [`SyntheticHook`].
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn add_synthetic_module(&mut self, names: Vec<Vec<u16>>) -> Result<ModuleId, Abrupt> {
        let id = u32::try_from(self.modules.records.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.modules.records.push(ModuleRecord::new(
            Kind::Synthetic { names },
            Status::Unlinked,
            0,
        ));
        Ok(id)
    }

    /// SetSyntheticModuleExport (§16.2.1.8.3†).
    ///
    /// # Errors
    /// A `ReferenceError` for a name the module does not export.
    pub fn set_synthetic_export(
        &mut self,
        m: ModuleId,
        name: &[u16],
        value: Value,
    ) -> Result<(), Abrupt> {
        self.synthetic_environment(m)?;
        let slot = match &self.record(m)?.kind {
            Kind::Synthetic { names } => names.iter().position(|n| n == name),
            Kind::Source { .. } => return Err(Abrupt::Internal("not a synthetic module")),
        };
        let Some(slot) = slot else {
            return Err(self.reference_error("the synthetic module has no such export"));
        };
        let env = self.record(m)?.env;
        if let Some(s) = self.heap.env_mut(env).and_then(|e| e.slots.get_mut(slot)) {
            *s = value;
        }
        Ok(())
    }

    /// The module's status.
    ///
    /// # Errors
    /// [`Abrupt::Internal`] for an unknown module.
    pub fn module_status(&self, m: ModuleId) -> Result<Status, Abrupt> {
        Ok(self.record(m)?.status)
    }

    /// The thrown value of a module whose evaluation failed.
    ///
    /// # Errors
    /// [`Abrupt::Internal`] for an unknown module.
    pub fn module_evaluation_error(&self, m: ModuleId) -> Result<Option<Value>, Abrupt> {
        Ok(self.record(m)?.evaluation_error)
    }

    /// The requests of a module, in order.
    ///
    /// # Errors
    /// [`Abrupt::Internal`] for an unknown module.
    pub fn module_requests(&self, m: ModuleId) -> Result<Vec<ModuleRequest>, Abrupt> {
        Ok(match &self.record(m)?.kind {
            Kind::Source { program, .. } => program.requested_modules.clone(),
            Kind::Synthetic { .. } => Vec::new(),
        })
    }

    fn codes_len(&self) -> usize {
        self.codes.len()
    }

    fn record(&self, m: ModuleId) -> Result<&ModuleRecord, Abrupt> {
        usize::try_from(m)
            .ok()
            .and_then(|i| self.modules.records.get(i))
            .ok_or(Abrupt::Internal("unknown module"))
    }

    fn record_mut(&mut self, m: ModuleId) -> Result<&mut ModuleRecord, Abrupt> {
        usize::try_from(m)
            .ok()
            .and_then(|i| self.modules.records.get_mut(i))
            .ok_or(Abrupt::Internal("unknown module"))
    }

    fn is_cyclic(&self, m: ModuleId) -> Result<bool, Abrupt> {
        Ok(matches!(self.record(m)?.kind, Kind::Source { .. }))
    }

    fn new_cap(&mut self) -> Result<Cap, Abrupt> {
        let ops = self.promise_ops()?;
        let (promise, resolve, reject) = (ops.new_capability)(self)?;
        Ok(Cap {
            promise,
            resolve,
            reject,
        })
    }

    fn then(&mut self, p: Value, f: Value, r: Value) -> Result<(), Abrupt> {
        let ops = self.promise_ops()?;
        (ops.then)(self, p, f, r)
    }

    /// A native closure over one module (its slot 0) or one value.
    fn closure_over(
        &mut self,
        f: crate::interp::NativeFn,
        slots: Vec<Value>,
    ) -> Result<Value, Abrupt> {
        let c = self.new_native("", 1, f)?;
        self.set_function_slots(c, slots);
        Ok(c)
    }

    /// A thrown value from an abrupt end, or the end itself when it is not a
    /// throw (it then goes straight up).
    fn thrown(e: Abrupt) -> Result<Value, Abrupt> {
        match e {
            Abrupt::Throw(v) => Ok(v),
            other => Err(other),
        }
    }

    // -----------------------------------------------------------------
    // Loading (§16.2.1.5.1)
    // -----------------------------------------------------------------

    /// LoadRequestedModules ( [ hostDefined ] ) (§16.2.1.5.1): the promise
    /// that settles when the graph is loaded.
    ///
    /// # Errors
    /// What making the promise or the host throws (uncatchable ends only;
    /// a load error rejects the promise).
    pub fn load_requested_modules(&mut self, m: ModuleId) -> Result<Value, Abrupt> {
        // 1. Let pc be ! NewPromiseCapability(%Promise%).
        let cap = self.new_cap()?;
        // 2. Let state be the GraphLoadingState Record { [[IsLoading]]: true,
        //    [[PendingModulesCount]]: 1, [[Visited]]: « », ... }.
        let g = u32::try_from(self.modules.graphs.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.modules.graphs.push(GraphLoading {
            cap,
            is_loading: true,
            pending: 1,
            visited: Vec::new(),
        });
        // 3. Perform InnerModuleLoading(state, module).
        self.inner_module_loading(g, m)?;
        // 4. Return pc.[[Promise]].
        Ok(cap.promise)
    }

    fn graph(&mut self, g: u32) -> Result<&mut GraphLoading, Abrupt> {
        usize::try_from(g)
            .ok()
            .and_then(|i| self.modules.graphs.get_mut(i))
            .ok_or(Abrupt::Internal("unknown graph loading state"))
    }

    /// The first attribute key the host does not support, if any
    /// (AllImportAttributesSupported, §16.2.1.2†).
    fn unsupported_attribute(&self, r: &ModuleRequest) -> bool {
        r.attributes
            .iter()
            .any(|a| !self.modules.supported_attributes.contains(&a.key))
    }

    /// InnerModuleLoading ( state, module ) (§16.2.1.5.1.1).
    fn inner_module_loading(&mut self, g: u32, m: ModuleId) -> Result<(), Abrupt> {
        // 1. If module is a Cyclic Module Record, module.[[Status]] is new,
        //    and state.[[Visited]] does not contain module, then
        let fresh = self.is_cyclic(m)?
            && self.record(m)?.status == Status::New
            && !self.graph(g)?.visited.contains(&m);
        if fresh {
            // a. Append module to state.[[Visited]].
            self.graph(g)?.visited.push(m);
            // b-c. pendingModulesCount += requestedModulesCount.
            let requests = self.module_requests(m)?;
            let n = u32::try_from(requests.len()).map_err(|_| Abrupt::OutOfMemory)?;
            let st = self.graph(g)?;
            st.pending = st.pending.saturating_add(n);
            // d. For each ModuleRequest Record request of
            //    module.[[RequestedModules]], do
            for (i, request) in requests.iter().enumerate() {
                let i32_ = u32::try_from(i).map_err(|_| Abrupt::OutOfMemory)?;
                if self.unsupported_attribute(request) {
                    // i. If AllImportAttributesSupported(request.[[Attributes]])
                    //    is false, then 1. Let error be ThrowCompletion(a newly
                    //    created SyntaxError object). 2. Perform
                    //    ContinueModuleLoading(state, error).
                    let e = self.syntax_error("an import attribute is not supported");
                    let e = Self::thrown(e)?;
                    self.continue_module_loading(g, Err(e))?;
                } else if let Some(Some(loaded)) = self.record(m)?.loaded.get(i).copied() {
                    // ii. Else if module.[[LoadedModules]] contains a
                    //     LoadedModuleRequest Record record such that
                    //     ModuleRequestsEqual(record, request) is true, then
                    //     Perform InnerModuleLoading(state, record.[[Module]]).
                    self.inner_module_loading(g, loaded)?;
                } else {
                    // iii. Else, Perform HostLoadImportedModule(module,
                    //      request, state.[[HostDefined]], state).
                    self.host_load(Referrer::Module(m), Some(i32_), request, Payload::Graph(g))?;
                }
                // iv. If state.[[IsLoading]] is false, return unused.
                if !self.graph(g)?.is_loading {
                    return Ok(());
                }
            }
        }
        // 2. Assert: state.[[PendingModulesCount]] ≥ 1.
        // 3. Set state.[[PendingModulesCount]] to
        //    state.[[PendingModulesCount]] - 1.
        let st = self.graph(g)?;
        st.pending = st.pending.saturating_sub(1);
        // 4. If state.[[PendingModulesCount]] = 0, then
        if st.pending == 0 {
            // a. Set state.[[IsLoading]] to false.
            st.is_loading = false;
            let visited = st.visited.clone();
            let cap = st.cap;
            // b. For each Cyclic Module Record loaded of state.[[Visited]], if
            //    loaded.[[Status]] is new, set loaded.[[Status]] to unlinked.
            for v in visited {
                let r = self.record_mut(v)?;
                if r.status == Status::New {
                    r.status = Status::Unlinked;
                }
            }
            // c. Perform ! Call(state.[[PromiseCapability]].[[Resolve]],
            //    undefined, « undefined »).
            self.call(cap.resolve, Value::UNDEFINED, &[Value::UNDEFINED])?;
        }
        // 5. Return unused.
        Ok(())
    }

    /// ContinueModuleLoading ( state, moduleCompletion ) (§16.2.1.5.1.2).
    fn continue_module_loading(
        &mut self,
        g: u32,
        completion: Result<ModuleId, Value>,
    ) -> Result<(), Abrupt> {
        // 1. If state.[[IsLoading]] is false, return unused.
        if !self.graph(g)?.is_loading {
            return Ok(());
        }
        match completion {
            // 2. If moduleCompletion is a normal completion, then a. Perform
            //    InnerModuleLoading(state, moduleCompletion.[[Value]]).
            Ok(m) => self.inner_module_loading(g, m),
            // 3. Else, a. Set state.[[IsLoading]] to false. b. Perform !
            //    Call(state.[[PromiseCapability]].[[Reject]], undefined,
            //    « moduleCompletion.[[Value]] »).
            Err(e) => {
                let st = self.graph(g)?;
                st.is_loading = false;
                let reject = st.cap.reject;
                self.call(reject, Value::UNDEFINED, &[e]).map(|_| ())
            }
        }
    }

    /// Asks the host (HostLoadImportedModule). Without a hook the load fails
    /// with a `TypeError`.
    fn host_load(
        &mut self,
        referrer: Referrer,
        request_index: Option<u32>,
        request: &ModuleRequest,
        payload: Payload,
    ) -> Result<(), Abrupt> {
        let t = u32::try_from(self.modules.pending.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.modules.pending.push(Some(Pending {
            referrer,
            request_index,
            payload,
        }));
        match self.modules.load_hook {
            Some(hook) => hook(self, referrer, request, LoadToken(t)),
            None => {
                let e = self.type_error("this host does not load modules");
                let e = Self::thrown(e)?;
                self.finish_loading_imported_module(LoadToken(t), Err(e))
            }
        }
    }

    /// FinishLoadingImportedModule ( referrer, moduleRequest, payload,
    /// result ) (§16.2.1.10†): the host's answer to one HostLoadImportedModule.
    ///
    /// # Errors
    /// [`Abrupt::Internal`] for a token already finished; uncatchable ends.
    pub fn finish_loading_imported_module(
        &mut self,
        token: LoadToken,
        result: Result<ModuleId, Value>,
    ) -> Result<(), Abrupt> {
        let pending = usize::try_from(token.0)
            .ok()
            .and_then(|i| self.modules.pending.get_mut(i))
            .and_then(Option::take)
            .ok_or(Abrupt::Internal("a load token finished twice"))?;
        if let Ok(m) = result {
            self.record(m)?;
        }
        // 1. If result is a normal completion, then
        if let (Ok(m), Referrer::Module(referrer), Some(i)) =
            (result, pending.referrer, pending.request_index)
        {
            let slot = usize::try_from(i)
                .ok()
                .and_then(|i| self.record_mut(referrer).ok()?.loaded.get_mut(i));
            if let Some(slot) = slot {
                match *slot {
                    // a. If referrer.[[LoadedModules]] contains a
                    //    LoadedModuleRequest Record record such that
                    //    ModuleRequestsEqual(record, moduleRequest) is true,
                    //    then i. Assert: record.[[Module]] and result.[[Value]]
                    //    are the same Module Record.
                    Some(existing) if existing != m => {
                        return Err(Abrupt::Internal(
                            "the host gave two modules for one request",
                        ));
                    }
                    // b. Else, append the LoadedModuleRequest Record.
                    _ => *slot = Some(m),
                }
            }
        }
        match pending.payload {
            // 2. If payload is a GraphLoadingState Record, then a. Perform
            //    ContinueModuleLoading(payload, result).
            Payload::Graph(g) => self.continue_module_loading(g, result),
            // 3. Else, a. Perform ContinueDynamicImport(payload, result).
            Payload::Dynamic(cap) => self.continue_dynamic_import(cap, result),
        }
    }

    // -----------------------------------------------------------------
    // import() (§13.3.10)
    // -----------------------------------------------------------------

    /// EvaluateImportCall ( specifierExpression [ , optionsExpression ] )
    /// (§13.3.10.1), from step 5, with the two values evaluated.
    pub(crate) fn import_call(
        &mut self,
        specifier: Value,
        options: Value,
    ) -> Result<Value, Abrupt> {
        // 1-2. Let referrer be GetActiveScriptOrModule(); if null, the
        //    current Realm Record.
        let referrer = self.active_referrer();
        // 7. Let promiseCapability be ! NewPromiseCapability(%Promise%).
        let cap = self.new_cap()?;
        match self.import_request(specifier, options) {
            // 8-12: IfAbruptRejectPromise.
            Err(Abrupt::Throw(e)) => {
                self.call(cap.reject, Value::UNDEFINED, &[e])?;
            }
            Err(other) => return Err(other),
            Ok(request) => {
                // 12. If AllImportAttributesSupported(attributes) is false,
                //     then a. Let error be ThrowCompletion(a newly created
                //     SyntaxError object). b. IfAbruptRejectPromise(error,
                //     promiseCapability).
                if self.unsupported_attribute(&request) {
                    let e = self.syntax_error("an import attribute is not supported");
                    let e = Self::thrown(e)?;
                    self.call(cap.reject, Value::UNDEFINED, &[e])?;
                } else {
                    // 13. Let moduleRequest be a new ModuleRequest Record. 14.
                    //     Perform HostLoadImportedModule(referrer,
                    //     moduleRequest, empty, promiseCapability).
                    self.host_load(referrer, None, &request, Payload::Dynamic(cap))?;
                }
            }
        }
        // 15. Return promiseCapability.[[Promise]].
        Ok(cap.promise)
    }

    /// Steps 8 to 11 of EvaluateImportCall: the specifier string and the
    /// attributes.
    fn import_request(
        &mut self,
        specifier: Value,
        options: Value,
    ) -> Result<ModuleRequest, Abrupt> {
        // 8. Let specifierString be Completion(ToString(specifier)).
        let spec = self.to_js_string(specifier)?;
        // 10. Let attributes be a new empty List.
        let mut attributes = Vec::new();
        // 11. If options is not undefined, then
        if options != Value::UNDEFINED {
            // a. If options is not an Object, then ... reject with a TypeError.
            if !self.heap.is_object(options) {
                return Err(self.type_error("the options of import() must be an object"));
            }
            // b. Let attributesObj be Completion(Get(options, "with")).
            let with = self.get_named(options, "with")?;
            // d. If attributesObj is not undefined, then
            if with != Value::UNDEFINED {
                // i. If attributesObj is not an Object, then reject.
                if !self.heap.is_object(with) {
                    return Err(self.type_error("import() options' with must be an object"));
                }
                // ii. Let entries be Completion(EnumerableOwnProperties(
                //     attributesObj, key+value)).
                for k in self.own_property_keys(with)? {
                    if crate::heap::Heap::key_symbol(k).is_some() {
                        continue;
                    }
                    if self.is_enumerable_own_property(with, k)? != Some(true) {
                        continue;
                    }
                    let v = self.internal_get(with, k, with)?;
                    // iv.1. If value is not a String, then reject with a
                    //       TypeError.
                    let Some(value) = self.heap.string(v).map(|s| s.units().collect()) else {
                        return Err(self.type_error("an import attribute's value must be a string"));
                    };
                    let kv = self.key_value(k)?;
                    let key = self.to_js_string(kv)?.units().collect();
                    attributes.push(crate::module::ImportAttribute { key, value });
                }
            }
        }
        Ok(ModuleRequest {
            specifier: spec.units().collect(),
            attributes,
        })
    }

    /// ContinueDynamicImport ( promiseCapability, moduleCompletion )
    /// (§16.2.1.11†).
    fn continue_dynamic_import(
        &mut self,
        cap: Cap,
        completion: Result<ModuleId, Value>,
    ) -> Result<(), Abrupt> {
        // 1. If moduleCompletion is an abrupt completion, then a. Perform !
        //    Call(promiseCapability.[[Reject]], undefined,
        //    « moduleCompletion.[[Value]] »). b. Return unused.
        let m = match completion {
            Ok(m) => m,
            Err(e) => return self.call(cap.reject, Value::UNDEFINED, &[e]).map(|_| ()),
        };
        // 2-3. Let loadPromise be module.LoadRequestedModules().
        let load = if self.is_cyclic(m)? {
            self.load_requested_modules(m)?
        } else {
            let ops = self.promise_ops()?;
            (ops.resolve)(self, Value::UNDEFINED)?
        };
        // 4. Let rejectedClosure be ... Call(promiseCapability.[[Reject]],
        //    undefined, « reason »).
        let on_rejected = self.closure_over(dynamic_rejected, vec![cap.reject])?;
        // 6. Let linkAndEvaluateClosure be ...
        let on_loaded = self.closure_over(
            dynamic_link_and_evaluate,
            vec![id_value(m), cap.resolve, cap.reject],
        )?;
        // 8. Perform PerformPromiseThen(loadPromise, linkAndEvaluate,
        //    onRejected).
        self.then(load, on_loaded, on_rejected)
    }

    // -----------------------------------------------------------------
    // Link (§16.2.1.5.2)
    // -----------------------------------------------------------------

    /// Link ( ) of a Cyclic Module Record (§16.2.1.5.2).
    ///
    /// # Errors
    /// The `SyntaxError` of an import that does not resolve.
    pub fn link_module(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        if !self.is_cyclic(m)? {
            return self.synthetic_environment(m);
        }
        // 1. Assert: module.[[Status]] is one of unlinked, linked,
        //    evaluating-async, or evaluated.
        if self.record(m)?.status == Status::New {
            return Err(self.type_error("the module's imports are not loaded"));
        }
        // 2. Let stack be a new empty List.
        let mut stack = Vec::new();
        // 3. Let result be Completion(InnerModuleLinking(module, stack, 0)).
        let result = self.inner_module_linking(m, &mut stack, 0);
        // 4. If result is an abrupt completion, then
        if let Err(e) = result {
            // a. For each Cyclic Module Record m of stack, do i. Assert:
            //    m.[[Status]] is linking. ii. Set m.[[Status]] to unlinked.
            for s in stack {
                self.record_mut(s)?.status = Status::Unlinked;
            }
            // b. Return ? result.
            return Err(e);
        }
        // 5-6. Return unused.
        Ok(())
    }

    /// GetImportedModule ( referrer, request ) (§16.2.1.9†).
    fn imported(&self, m: ModuleId, request: u32) -> Result<ModuleId, Abrupt> {
        usize::try_from(request)
            .ok()
            .and_then(|i| self.record(m).ok()?.loaded.get(i).copied().flatten())
            .ok_or(Abrupt::Internal("an imported module is not loaded"))
    }

    /// InnerModuleLinking ( module, stack, index ) (§16.2.1.5.2.1).
    fn inner_module_linking(
        &mut self,
        m: ModuleId,
        stack: &mut Vec<ModuleId>,
        index: u32,
    ) -> Result<u32, Abrupt> {
        // 1. If module is not a Cyclic Module Record, then a. Perform ?
        //    module.Link(). b. Return index.
        if !self.is_cyclic(m)? {
            self.synthetic_environment(m)?;
            return Ok(index);
        }
        // 2. If module.[[Status]] is one of linking, linked, evaluating-async,
        //    or evaluated, then a. Return index.
        if matches!(
            self.record(m)?.status,
            Status::Linking | Status::Linked | Status::EvaluatingAsync | Status::Evaluated
        ) {
            return Ok(index);
        }
        // 3. Assert: module.[[Status]] is unlinked. 4-8.
        if self.record(m)?.status != Status::Unlinked {
            return Err(Abrupt::Internal("linking a module that is being evaluated"));
        }
        let r = self.record_mut(m)?;
        r.status = Status::Linking;
        r.dfs_index = index;
        r.dfs_ancestor_index = index;
        let mut index = index.saturating_add(1);
        stack.push(m);
        // 9. For each ModuleRequest Record required of
        //    module.[[RequestedModules]], do
        let n = self.record(m)?.loaded.len();
        for i in 0..n {
            let i = u32::try_from(i).map_err(|_| Abrupt::OutOfMemory)?;
            // a. Let requiredModule be GetImportedModule(module, required).
            let req = self.imported(m, i)?;
            // b. Set index to ? InnerModuleLinking(requiredModule, stack,
            //    index).
            index = self.inner_module_linking(req, stack, index)?;
            // c. If requiredModule is a Cyclic Module Record, then ... ii. If
            //    requiredModule.[[Status]] is linking, then set
            //    module.[[DFSAncestorIndex]] to min(...).
            if self.is_cyclic(req)? && self.record(req)?.status == Status::Linking {
                let a = self.record(req)?.dfs_ancestor_index;
                let r = self.record_mut(m)?;
                r.dfs_ancestor_index = r.dfs_ancestor_index.min(a);
            }
        }
        // 10. Perform ? module.InitializeEnvironment().
        self.initialize_environment(m)?;
        // 11-12 (asserts). 13. If module.[[DFSAncestorIndex]] =
        //    module.[[DFSIndex]], then
        let r = self.record(m)?;
        if r.dfs_ancestor_index == r.dfs_index {
            // a-b. Repeat: pop requiredModule; set its status to linked;
            //    until requiredModule is module.
            while let Some(top) = stack.pop() {
                self.record_mut(top)?.status = Status::Linked;
                if top == m {
                    break;
                }
            }
        }
        // 14. Return index.
        Ok(index)
    }

    /// The program of a Source Text Module Record.
    fn program(&self, m: ModuleId) -> Result<(&ModuleProgram, u32), Abrupt> {
        match &self.record(m)?.kind {
            Kind::Source { program, base } => Ok((program, *base)),
            Kind::Synthetic { .. } => Err(Abrupt::Internal("not a source text module")),
        }
    }

    /// The slot of a module's binding `name`.
    fn slot_of(&self, m: ModuleId, name: &[u16]) -> Result<u32, Abrupt> {
        match &self.record(m)?.kind {
            Kind::Source { program, .. } => program
                .bindings
                .iter()
                .find(|b| b.name == name)
                .map(|b| b.slot)
                .ok_or(Abrupt::Internal("a local export names no binding")),
            Kind::Synthetic { names } => names
                .iter()
                .position(|n| n == name)
                .and_then(|p| u32::try_from(p).ok())
                .ok_or(Abrupt::Internal("a synthetic module has no such export")),
        }
    }

    /// A synthetic module's environment (its Link, §16.2.1.8.2† and
    /// InitializeEnvironment: every export bound to `undefined`).
    fn synthetic_environment(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        if self.record(m)?.env != Value::UNDEFINED {
            return Ok(());
        }
        let n = match &self.record(m)?.kind {
            Kind::Synthetic { names } => names.len(),
            Kind::Source { .. } => return Err(Abrupt::Internal("not a synthetic module")),
        };
        let env = self.heap.alloc(Cell::Env(Env {
            parent: Value::UNDEFINED,
            slots: vec![Value::UNDEFINED; n],
        }))?;
        let r = self.record_mut(m)?;
        r.env = env;
        if r.status == Status::Unlinked {
            r.status = Status::Linked;
        }
        Ok(())
    }

    /// InitializeEnvironment ( ) (§16.2.1.6.4).
    fn initialize_environment(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        let (program, base) = self.program(m)?;
        let indirect: Vec<Vec<u16>> = program
            .indirect_export_entries
            .iter()
            .filter_map(|e| e.export_name.clone())
            .collect();
        let imports = program.import_entries.clone();
        let bindings = program.bindings.clone();
        let env_size = program.env_size;
        // 1. For each ExportEntry Record e of module.[[IndirectExportEntries]],
        //    do a. Assert: e.[[ExportName]] is not null. b. Let resolution be
        //    module.ResolveExport(e.[[ExportName]]). c. If resolution is
        //    either null or ambiguous, throw a SyntaxError exception.
        for name in &indirect {
            let mut set = Vec::new();
            if !matches!(
                self.resolve_export(m, name, &mut set)?,
                Resolution::Found(_)
            ) {
                return Err(self.syntax_error(&format!(
                    "the export {} does not resolve",
                    String::from_utf16_lossy(name)
                )));
            }
        }
        // 4-6. Let env be NewModuleEnvironment(realm.[[GlobalEnv]]); set
        //    module.[[Environment]] to env.
        let n = usize::try_from(env_size).map_err(|_| Abrupt::OutOfMemory)?;
        let env = self.heap.alloc(Cell::Env(Env {
            parent: Value::UNDEFINED,
            slots: vec![Value::HOLE; n],
        }))?;
        self.record_mut(m)?.env = env;
        let base = usize::try_from(base).map_err(|_| Abrupt::OutOfMemory)?;
        for b in &bindings {
            let slot = usize::try_from(b.slot).map_err(|_| Abrupt::OutOfMemory)?;
            let v = match &b.init {
                // 7. For each ImportEntry Record in of module.[[ImportEntries]]:
                ModuleBindingInit::Import(e) | ModuleBindingInit::Namespace(e) => {
                    let entry = usize::try_from(*e)
                        .ok()
                        .and_then(|e| imports.get(e))
                        .ok_or(Abrupt::Internal("an import entry is out of range"))?;
                    // a. Let importedModule be GetImportedModule(module,
                    //    in.[[ModuleRequest]]).
                    let imported = self.imported(m, entry.module_request)?;
                    match &entry.import_name {
                        // b. If in.[[ImportName]] is namespace-object, then
                        //    i. Let namespace be GetModuleNamespace(
                        //    importedModule). ii-iii. Create and initialize an
                        //    immutable binding to namespace.
                        ImportName::Namespace => self.module_namespace(imported)?,
                        // c. Else, i. Let resolution be importedModule.
                        //    ResolveExport(in.[[ImportName]]).
                        ImportName::Name(name) => {
                            let mut set = Vec::new();
                            match self.resolve_export(imported, name, &mut set)? {
                                // ii. If resolution is either null or
                                //     ambiguous, throw a SyntaxError.
                                Resolution::Null | Resolution::Ambiguous => {
                                    return Err(self.syntax_error(&format!(
                                        "the requested module does not provide an export named {}",
                                        String::from_utf16_lossy(name)
                                    )));
                                }
                                // iii. If resolution.[[BindingName]] is
                                //      NAMESPACE, then the namespace of
                                //      resolution.[[Module]].
                                Resolution::Found(Resolved::Namespace(t)) => {
                                    self.module_namespace(t)?
                                }
                                // iv. Else, CreateImportBinding(in.[[LocalName]],
                                //     resolution.[[Module]],
                                //     resolution.[[BindingName]]).
                                Resolution::Found(Resolved::Binding(t, s)) => self
                                    .new_host_object(
                                        Value::NULL,
                                        TAG_IMPORT,
                                        vec![id_value(t), id_value(s)],
                                        None,
                                    )?,
                            }
                        }
                    }
                }
                // 21.a.ii / 24: a var binding initialized to undefined.
                ModuleBindingInit::Undefined => Value::UNDEFINED,
                // 24.a.i: let, const and class bindings stay uninitialized.
                ModuleBindingInit::Uninitialized => Value::HOLE,
                // 24.a.iii: a function declaration's InstantiateFunctionObject
                //    over env.
                ModuleBindingInit::Function(f) => {
                    let f = usize::try_from(*f).map_err(|_| Abrupt::OutOfMemory)?;
                    let code = base
                        .checked_add(f)
                        .ok_or(Abrupt::Internal("function index"))?;
                    self.new_closure(code, env)?
                }
            };
            if let Some(s) = self.heap.env_mut(env).and_then(|e| e.slots.get_mut(slot)) {
                *s = v;
            }
        }
        Ok(())
    }

    /// ResolveExport ( exportName [ , resolveSet ] ) (§16.2.1.6.3), and a
    /// synthetic module's (§16.2.1.8.2†).
    fn resolve_export(
        &mut self,
        m: ModuleId,
        name: &[u16],
        set: &mut Vec<(ModuleId, Vec<u16>)>,
    ) -> Result<Resolution, Abrupt> {
        if !self.is_cyclic(m)? {
            return Ok(match self.slot_of(m, name) {
                Ok(s) => Resolution::Found(Resolved::Binding(m, s)),
                Err(_) => Resolution::Null,
            });
        }
        // 2. For each Record { [[Module]], [[ExportName]] } r of resolveSet,
        //    if module and r.[[Module]] are the same Module Record and
        //    exportName is r.[[ExportName]], then a. Assert: this is a
        //    circular import request. b. Return null.
        if set.iter().any(|(sm, sn)| *sm == m && sn == name) {
            return Ok(Resolution::Null);
        }
        // 3. Append the Record { [[Module]]: module, [[ExportName]]:
        //    exportName } to resolveSet.
        set.push((m, name.to_vec()));
        let (program, _) = self.program(m)?;
        // 4. For each ExportEntry Record e of module.[[LocalExportEntries]],
        //    if exportName is e.[[ExportName]], then return ResolvedBinding
        //    Record { [[Module]]: module, [[BindingName]]: e.[[LocalName]] }.
        let local = program
            .local_export_entries
            .iter()
            .find(|e| e.export_name.as_deref() == Some(name))
            .and_then(|e| e.local_name.clone());
        if let Some(local) = local {
            let s = self.slot_of(m, &local)?;
            return Ok(Resolution::Found(Resolved::Binding(m, s)));
        }
        // 5. For each ExportEntry Record e of module.[[IndirectExportEntries]],
        //    if exportName is e.[[ExportName]], then
        let indirect = program
            .indirect_export_entries
            .iter()
            .find(|e| e.export_name.as_deref() == Some(name))
            .map(|e| (e.module_request, e.import_name.clone()));
        if let Some((Some(req), import_name)) = indirect {
            // a. Let importedModule be GetImportedModule(module,
            //    e.[[ModuleRequest]]).
            let imported = self.imported(m, req)?;
            return match import_name {
                // b. If e.[[ImportName]] is all, then ... Return
                //    ResolvedBinding Record { [[Module]]: importedModule,
                //    [[BindingName]]: NAMESPACE }.
                Some(ExportImportName::All) => Ok(Resolution::Found(Resolved::Namespace(imported))),
                // c. Else, ... Return importedModule.ResolveExport(
                //    e.[[ImportName]], resolveSet).
                Some(ExportImportName::Name(n)) => self.resolve_export(imported, &n, set),
                _ => Err(Abrupt::Internal("an indirect export is malformed")),
            };
        }
        // 6. If exportName is "default", then ... Return null.
        if name == "default".encode_utf16().collect::<Vec<u16>>().as_slice() {
            return Ok(Resolution::Null);
        }
        // 7. Let starResolution be null.
        let mut star: Option<Resolved> = None;
        let stars: Vec<u32> = self
            .program(m)?
            .0
            .star_export_entries
            .iter()
            .filter_map(|e| e.module_request)
            .collect();
        // 8. For each ExportEntry Record e of module.[[StarExportEntries]], do
        for req in stars {
            // a. Let importedModule be GetImportedModule(module,
            //    e.[[ModuleRequest]]).
            let imported = self.imported(m, req)?;
            // b. Let resolution be importedModule.ResolveExport(exportName,
            //    resolveSet).
            match self.resolve_export(imported, name, set)? {
                // c. If resolution is ambiguous, return ambiguous.
                Resolution::Ambiguous => return Ok(Resolution::Ambiguous),
                Resolution::Null => {}
                // d. If resolution is not null, then
                Resolution::Found(r) => match star {
                    // ii. If starResolution is null, set it to resolution.
                    None => star = Some(r),
                    // iii. Else, 1-3: a different module or a different
                    //      binding name is ambiguous.
                    Some(s) if s != r => return Ok(Resolution::Ambiguous),
                    Some(_) => {}
                },
            }
        }
        // 9. Return starResolution.
        Ok(star.map_or(Resolution::Null, Resolution::Found))
    }

    /// GetExportedNames ( [ exportStarSet ] ) (§16.2.1.6.2).
    fn exported_names(
        &mut self,
        m: ModuleId,
        star_set: &mut Vec<ModuleId>,
    ) -> Result<Vec<Vec<u16>>, Abrupt> {
        let (program, _) = match &self.record(m)?.kind {
            Kind::Synthetic { names } => return Ok(names.clone()),
            Kind::Source { .. } => self.program(m)?,
        };
        // 2. If exportStarSet contains module, then ... Return « ».
        if star_set.contains(&m) {
            return Ok(Vec::new());
        }
        // 3. Append module to exportStarSet.
        star_set.push(m);
        // 4-6. The names of the local and indirect export entries.
        let mut names: Vec<Vec<u16>> = program
            .local_export_entries
            .iter()
            .chain(&program.indirect_export_entries)
            .filter_map(|e| e.export_name.clone())
            .collect();
        let stars: Vec<u32> = program
            .star_export_entries
            .iter()
            .filter_map(|e| e.module_request)
            .collect();
        let default: Vec<u16> = "default".encode_utf16().collect();
        // 7. For each ExportEntry Record e of module.[[StarExportEntries]], do
        for req in stars {
            let requested = self.imported(m, req)?;
            // b. Let starNames be requestedModule.GetExportedNames(
            //    exportStarSet). c. For each n of starNames, if n is not
            //    "default" and exportedNames does not contain n, append n.
            for n in self.exported_names(requested, star_set)? {
                if n != default && !names.contains(&n) {
                    names.push(n);
                }
            }
        }
        Ok(names)
    }

    /// GetModuleNamespace ( module ) (§16.2.1.12†): made once, then kept.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`]; [`Abrupt::Internal`] for an unknown module.
    pub fn module_namespace(&mut self, m: ModuleId) -> Result<Value, Abrupt> {
        // 1-2. Let namespace be module.[[Namespace]].
        let ns = self.record(m)?.namespace;
        if ns != Value::UNDEFINED {
            return Ok(ns);
        }
        // 3.a. Let exportedNames be module.GetExportedNames().
        let names = self.exported_names(m, &mut Vec::new())?;
        // b-c. unambiguousNames: the names whose ResolveExport is a
        //    ResolvedBinding Record.
        let mut exports = Vec::new();
        for n in names {
            if let Resolution::Found(r) = self.resolve_export(m, &n, &mut Vec::new())? {
                exports.push((n, r));
            }
        }
        // d. Set namespace to ModuleNamespaceCreate(module, unambiguousNames)
        //    (§10.4.6.12): exports sorted by code unit order, the prototype
        //    null, not extensible, and @@toStringTag "Module" (§28.3.1).
        exports.sort_by(|a, b| a.0.cmp(&b.0));
        let ns = self.heap.new_object(Value::NULL, ObjKind::Exotic)?;
        let tag = self.well_known_key(wk::TO_STRING_TAG)?;
        let module = self.new_string("Module")?;
        self.heap.define(ns, tag, module, Attrs(0))?;
        if let Some(o) = self.heap.obj_mut(ns) {
            o.extensible = false;
        }
        self.modules.namespaces.insert(ns.bits(), exports);
        self.record_mut(m)?.namespace = ns;
        Ok(ns)
    }

    /// Whether `o` is a module namespace object.
    pub(crate) fn is_namespace(&self, o: Value) -> bool {
        self.modules.namespaces.contains_key(&o.bits())
    }

    /// The internal methods of a module namespace exotic object (§10.4.6)
    /// that the exotic dispatch asks for; `None` for another object.
    pub(crate) fn namespace_op(
        &mut self,
        o: Value,
        op: &ExoticOp,
    ) -> Result<Option<ExoticAnswer>, Abrupt> {
        let Some(exports) = self.modules.namespaces.get(&o.bits()) else {
            return Ok(None);
        };
        let find = |k: Key, vm: &Vm| -> Option<Resolved> {
            let s = vm.heap.key_string(k)?;
            let units: Vec<u16> = s.units().collect();
            exports.iter().find(|(n, _)| *n == units).map(|(_, r)| *r)
        };
        let answer = match op {
            ExoticOp::GetOwnProperty(k) => {
                // §10.4.6.5 1. If P is a Symbol, return
                //    OrdinaryGetOwnProperty(O, P).
                if crate::heap::Heap::key_symbol(*k).is_some() {
                    return Ok(Some(ExoticAnswer::Ordinary));
                }
                // 2-3. If exports does not contain P, return undefined.
                let Some(r) = find(*k, self) else {
                    return Ok(Some(ExoticAnswer::Descriptor(None)));
                };
                // 4. Let value be ? O.[[Get]](P, O). 5. Return
                //    PropertyDescriptor { [[Value]]: value, [[Writable]]: true,
                //    [[Enumerable]]: true, [[Configurable]]: false }.
                let value = self.namespace_value(r)?;
                ExoticAnswer::Descriptor(Some(PropDesc {
                    value: Some(value),
                    writable: Some(true),
                    enumerable: Some(true),
                    configurable: Some(false),
                    ..PropDesc::default()
                }))
            }
            ExoticOp::DefineOwnProperty(k, d) => {
                // §10.4.6.6 1. If P is a Symbol, return
                //    ! OrdinaryDefineOwnProperty(O, P, Desc).
                if crate::heap::Heap::key_symbol(*k).is_some() {
                    return Ok(Some(ExoticAnswer::Ordinary));
                }
                // 2. Let current be ? O.[[GetOwnProperty]](P). 3. If current is
                //    undefined, return false.
                let Some(r) = find(*k, self) else {
                    return Ok(Some(ExoticAnswer::Done(false)));
                };
                let current = self.namespace_value(r)?;
                // 4-7: configurable true, enumerable false, an accessor, or
                //    writable false is refused.
                let refused = d.configurable == Some(true)
                    || d.enumerable == Some(false)
                    || d.is_accessor()
                    || d.writable == Some(false);
                // 8. If Desc has a [[Value]] field, return
                //    SameValue(Desc.[[Value]], current.[[Value]]). 9. Return true.
                let same = d.value.is_none_or(|v| self.same_value(v, current));
                ExoticAnswer::Done(!refused && same)
            }
            ExoticOp::Delete(k) => {
                // §10.4.6.10 1. If P is a Symbol, return ! OrdinaryDelete(O, P).
                if crate::heap::Heap::key_symbol(*k).is_some() {
                    return Ok(Some(ExoticAnswer::Ordinary));
                }
                // 2-4. If exports contains P, return false. Return true.
                ExoticAnswer::Done(find(*k, self).is_none())
            }
            ExoticOp::OwnPropertyKeys => {
                // §10.4.6.11 1-4: exports, then the symbol keys (the engine
                // appends the ordinary keys).
                let names: Vec<Vec<u16>> = exports.iter().map(|(n, _)| n.clone()).collect();
                let mut keys = Vec::with_capacity(names.len());
                for n in names {
                    let s = JsString::from_units(&n).map_err(|_| Abrupt::OutOfMemory)?;
                    keys.push(self.heap.intern(&s)?);
                }
                ExoticAnswer::Keys(keys)
            }
        };
        Ok(Some(answer))
    }

    /// `[[HasProperty]]` of a namespace (§10.4.6.7): `None` for a symbol key
    /// (ordinary).
    pub(crate) fn namespace_has(&self, o: Value, k: Key) -> Option<bool> {
        let exports = self.modules.namespaces.get(&o.bits())?;
        if crate::heap::Heap::key_symbol(k).is_some() {
            return None;
        }
        let units: Vec<u16> = self.heap.key_string(k)?.units().collect();
        Some(exports.iter().any(|(n, _)| *n == units))
    }

    /// `[[Get]]` of an export (§10.4.6.8 steps 4 to 13).
    fn namespace_value(&mut self, r: Resolved) -> Result<Value, Abrupt> {
        match r {
            // 10. If binding.[[BindingName]] is NAMESPACE, then a. Return
            //     GetModuleNamespace(targetModule).
            Resolved::Namespace(t) => self.module_namespace(t),
            Resolved::Binding(t, s) => self.binding_value(t, s),
        }
    }

    /// The value of slot `s` of module `t`'s environment: §10.4.6.8 steps 11
    /// to 13 ("If targetEnv is empty, throw a ReferenceError exception.
    /// Return ? targetEnv.GetBindingValue(binding.[[BindingName]], true.)").
    fn binding_value(&mut self, t: ModuleId, s: u32) -> Result<Value, Abrupt> {
        let env = self.record(t)?.env;
        let i = usize::try_from(s).map_err(|_| Abrupt::OutOfMemory)?;
        let v = self.heap.env(env).and_then(|e| e.slots.get(i)).copied();
        match v {
            Some(v) if v != Value::HOLE => Ok(v),
            _ => Err(self.reference_error("an imported binding is not initialized yet")),
        }
    }

    /// [`crate::bytecode::Instr::GetImportBinding`]: GetBindingValue of an
    /// import binding (§9.1.1.5.1 step 3).
    pub(crate) fn get_import_binding(&mut self, env: Value, idx: u32) -> Result<Value, Abrupt> {
        let i = usize::try_from(idx).map_err(|_| Abrupt::Internal("env slot"))?;
        let v = self
            .heap
            .env(env)
            .and_then(|e| e.slots.get(i))
            .copied()
            .ok_or(Abrupt::Internal("GetImportBinding on a bad environment"))?;
        if v == Value::HOLE {
            return Err(self.reference_error("an import is not linked"));
        }
        if self.host_tag(v) == Some(TAG_IMPORT) {
            let t = self.host_slot(v, 0).and_then(int);
            let s = self.host_slot(v, 1).and_then(int);
            let (Some(t), Some(s)) = (t, s) else {
                return Err(Abrupt::Internal("a bad import binding"));
            };
            return self.binding_value(t, s);
        }
        Ok(v)
    }

    /// The interpreter's module instructions; `None` for another.
    #[inline(never)]
    pub(crate) fn step_module(&mut self, ins: &Instr) -> Result<Option<Flow>, Abrupt> {
        match *ins {
            // §9.1.1.5.1 GetBindingValue of an import binding.
            Instr::GetImportBinding { dst, env, idx } => {
                let e = self.r(env)?;
                let v = self.get_import_binding(e, idx)?;
                self.w(dst, v)?;
            }
            // §13.3.10.1 EvaluateImportCall, from step 5.
            Instr::ImportCall {
                dst,
                specifier,
                options,
            } => {
                let (s, o) = (self.r(specifier)?, self.r(options)?);
                let v = self.import_call(s, o)?;
                self.w(dst, v)?;
            }
            // §13.3.12.1 ImportMeta.
            Instr::ImportMeta { dst } => {
                let v = self.import_meta()?;
                self.w(dst, v)?;
            }
            _ => return Ok(None),
        }
        self.pc = self.pc.saturating_add(1);
        Ok(Some(Flow::Continue))
    }

    /// [`crate::bytecode::Instr::ImportMeta`] (§13.3.12.1): the running
    /// module's `import.meta`, made on first use with the host's properties.
    pub(crate) fn import_meta(&mut self) -> Result<Value, Abrupt> {
        // 1. Let module be GetActiveScriptOrModule(). 2. Assert: module is a
        //    Source Text Module Record.
        let Referrer::Module(m) = self.active_referrer() else {
            return Err(Abrupt::Internal("import.meta outside a module"));
        };
        // 3. Let importMeta be module.[[ImportMeta]].
        let meta = self.record(m)?.import_meta;
        if meta != Value::UNDEFINED {
            return Ok(meta);
        }
        // 4.a. Set importMeta to OrdinaryObjectCreate(null).
        let meta = self.heap.new_object(Value::NULL, ObjKind::Plain)?;
        // b-e. HostGetImportMetaProperties, CreateDataPropertyOrThrow of each,
        //    HostFinalizeImportMeta.
        if let Some(hook) = self.modules.meta_hook {
            hook(self, m, meta)?;
        }
        // f. Set module.[[ImportMeta]] to importMeta.
        self.record_mut(m)?.import_meta = meta;
        Ok(meta)
    }

    // -----------------------------------------------------------------
    // Evaluate (§16.2.1.5.3)
    // -----------------------------------------------------------------

    /// Evaluate ( ) (§16.2.1.5.3): the promise that settles when the module
    /// and its imports have run (with top-level `await`).
    ///
    /// # Errors
    /// Uncatchable ends; a thrown error rejects the promise.
    pub fn evaluate_module(&mut self, m: ModuleId) -> Result<Value, Abrupt> {
        if !self.is_cyclic(m)? {
            let cap = self.new_cap()?;
            match self.evaluate_synthetic(m)? {
                Ok(()) => self.call(cap.resolve, Value::UNDEFINED, &[Value::UNDEFINED])?,
                Err(e) => self.call(cap.reject, Value::UNDEFINED, &[e])?,
            };
            return Ok(cap.promise);
        }
        let mut module = m;
        // 1. Assert: module.[[Status]] is one of linked, evaluating-async, or
        //    evaluated.
        let st = self.record(module)?.status;
        if !matches!(
            st,
            Status::Linked | Status::EvaluatingAsync | Status::Evaluated
        ) {
            return Err(self.type_error("the module is not linked"));
        }
        // 2. If module.[[Status]] is either evaluating-async or evaluated, set
        //    module to module.[[CycleRoot]] (when it has one).
        if matches!(st, Status::EvaluatingAsync | Status::Evaluated)
            && let Some(root) = self.record(module)?.cycle_root
        {
            module = root;
        }
        // 3. If module.[[TopLevelCapability]] is not empty, then a. Return
        //    module.[[TopLevelCapability]].[[Promise]].
        if let Some(cap) = self.record(module)?.top_level_capability {
            return Ok(cap.promise);
        }
        // 4. Let stack be a new empty List.
        let mut stack = Vec::new();
        // 5-6. Let capability be ! NewPromiseCapability(%Promise%); set
        //    module.[[TopLevelCapability]] to capability.
        let cap = self.new_cap()?;
        self.record_mut(module)?.top_level_capability = Some(cap);
        // 7. Let result be Completion(InnerModuleEvaluation(module, stack, 0)).
        match self.inner_module_evaluation(module, &mut stack, 0) {
            // 8. If result is an abrupt completion, then
            Err(Abrupt::Throw(e)) => {
                // a. For each Cyclic Module Record m of stack, do ... Set
                //    m.[[Status]] to evaluated; set m.[[EvaluationError]] to
                //    result.
                for s in stack {
                    let r = self.record_mut(s)?;
                    r.status = Status::Evaluated;
                    r.evaluation_error = Some(e);
                }
                // d. Perform ! Call(capability.[[Reject]], undefined,
                //    « result.[[Value]] »).
                self.call(cap.reject, Value::UNDEFINED, &[e])?;
            }
            Err(other) => return Err(other),
            // 9. Else, ... b. If module.[[AsyncEvaluation]] is false, then
            //    ... ii. Perform ! Call(capability.[[Resolve]], undefined,
            //    « undefined »).
            Ok(_) => {
                if self.record(module)?.async_order.is_none() {
                    self.call(cap.resolve, Value::UNDEFINED, &[Value::UNDEFINED])?;
                }
            }
        }
        // 10. Return capability.[[Promise]].
        Ok(cap.promise)
    }

    /// A synthetic module's Evaluate (§16.2.1.8.2†): its evaluation steps,
    /// once; the thrown value of a failure.
    fn evaluate_synthetic(&mut self, m: ModuleId) -> Result<Result<(), Value>, Abrupt> {
        self.synthetic_environment(m)?;
        let r = self.record(m)?;
        if r.status == Status::Evaluated {
            return Ok(r.evaluation_error.map_or(Ok(()), Err));
        }
        self.record_mut(m)?.status = Status::Evaluating;
        let result = match self.modules.synthetic_hook {
            Some(hook) => hook(self, m),
            None => Ok(()),
        };
        let error = match result {
            Ok(()) => None,
            Err(e) => Some(Self::thrown(e)?),
        };
        let r = self.record_mut(m)?;
        r.status = Status::Evaluated;
        r.evaluation_error = error;
        Ok(error.map_or(Ok(()), Err))
    }

    /// InnerModuleEvaluation ( module, stack, index ) (§16.2.1.5.3.1).
    fn inner_module_evaluation(
        &mut self,
        m: ModuleId,
        stack: &mut Vec<ModuleId>,
        index: u32,
    ) -> Result<u32, Abrupt> {
        // 1. If module is not a Cyclic Module Record, then ... If promise is
        //    rejected, return ThrowCompletion(promise.[[PromiseResult]]).
        //    Return index.
        if !self.is_cyclic(m)? {
            return match self.evaluate_synthetic(m)? {
                Ok(()) => Ok(index),
                Err(e) => Err(Abrupt::Throw(e)),
            };
        }
        // 2. If module.[[Status]] is either evaluating-async or evaluated,
        //    then a. If module.[[EvaluationError]] is empty, return index. b.
        //    Otherwise, return ? module.[[EvaluationError]].
        let r = self.record(m)?;
        if matches!(r.status, Status::EvaluatingAsync | Status::Evaluated) {
            return match r.evaluation_error {
                None => Ok(index),
                Some(e) => Err(Abrupt::Throw(e)),
            };
        }
        // 3. If module.[[Status]] is evaluating, return index.
        if r.status == Status::Evaluating {
            return Ok(index);
        }
        // 4. Assert: module.[[Status]] is linked.
        if r.status != Status::Linked {
            return Err(Abrupt::Internal("evaluating a module that is not linked"));
        }
        // 5-10.
        let r = self.record_mut(m)?;
        r.status = Status::Evaluating;
        r.dfs_index = index;
        r.dfs_ancestor_index = index;
        r.pending_async_dependencies = 0;
        let mut index = index.saturating_add(1);
        stack.push(m);
        // 11. For each ModuleRequest Record required of
        //     module.[[RequestedModules]], do
        let n = self.record(m)?.loaded.len();
        for i in 0..n {
            let i = u32::try_from(i).map_err(|_| Abrupt::OutOfMemory)?;
            // a. Let requiredModule be GetImportedModule(module, required).
            let mut req = self.imported(m, i)?;
            // b. Set index to ? InnerModuleEvaluation(requiredModule, stack,
            //    index).
            index = self.inner_module_evaluation(req, stack, index)?;
            // c. If requiredModule is a Cyclic Module Record, then
            if !self.is_cyclic(req)? {
                continue;
            }
            // ii. If requiredModule.[[Status]] is evaluating, then set
            //     module.[[DFSAncestorIndex]] to min(...).
            if self.record(req)?.status == Status::Evaluating {
                let a = self.record(req)?.dfs_ancestor_index;
                let r = self.record_mut(m)?;
                r.dfs_ancestor_index = r.dfs_ancestor_index.min(a);
            } else {
                // iii. Else, 1. Set requiredModule to
                //      requiredModule.[[CycleRoot]]. 3. If
                //      requiredModule.[[EvaluationError]] is not empty,
                //      return ? requiredModule.[[EvaluationError]].
                if let Some(root) = self.record(req)?.cycle_root {
                    req = root;
                }
                if let Some(e) = self.record(req)?.evaluation_error {
                    return Err(Abrupt::Throw(e));
                }
            }
            // iv. If requiredModule.[[AsyncEvaluation]] is true, then 1. Set
            //     module.[[PendingAsyncDependencies]] to +1. 2. Append module
            //     to requiredModule.[[AsyncParentModules]].
            if self.record(req)?.async_order.is_some() {
                let r = self.record_mut(m)?;
                r.pending_async_dependencies = r.pending_async_dependencies.saturating_add(1);
                self.record_mut(req)?.async_parent_modules.push(m);
            }
        }
        let has_tla = self.program(m)?.0.has_tla;
        // 12. If module.[[PendingAsyncDependencies]] > 0 or module.[[HasTLA]]
        //     is true, then
        if self.record(m)?.pending_async_dependencies > 0 || has_tla {
            // a-b. Set module.[[AsyncEvaluationOrder]] to
            //      IncrementModuleAsyncEvaluationCount().
            self.modules.async_count = self.modules.async_count.saturating_add(1);
            let order = self.modules.async_count;
            let r = self.record_mut(m)?;
            r.async_order = Some(order);
            r.async_ever = true;
            // c. If module.[[PendingAsyncDependencies]] = 0, perform
            //    ExecuteAsyncModule(module).
            if r.pending_async_dependencies == 0 {
                self.execute_async_module(m)?;
            }
        } else {
            // 13. Else, a. Perform ? module.ExecuteModule().
            self.execute_module(m)?;
        }
        // 14-15 (asserts). 16. If module.[[DFSAncestorIndex]] =
        //     module.[[DFSIndex]], then
        let r = self.record(m)?;
        if r.dfs_ancestor_index == r.dfs_index {
            // a-b. Repeat, while done is false: pop requiredModule; set its
            //    status to evaluated if its [[AsyncEvaluation]] is false and
            //    to evaluating-async otherwise; done is requiredModule being
            //    module; set requiredModule.[[CycleRoot]] to module.
            while let Some(top) = stack.pop() {
                let r = self.record_mut(top)?;
                r.status = if r.async_order.is_none() {
                    Status::Evaluated
                } else {
                    Status::EvaluatingAsync
                };
                r.cycle_root = Some(m);
                if top == m {
                    break;
                }
            }
        }
        // 17. Return index.
        Ok(index)
    }

    /// The module body as a closure over its environment.
    fn body(&mut self, m: ModuleId) -> Result<Value, Abrupt> {
        let (program, base) = self.program(m)?;
        let main = base
            .checked_add(program.program.main)
            .ok_or(Abrupt::Internal("function index"))?;
        let main = usize::try_from(main).map_err(|_| Abrupt::OutOfMemory)?;
        let env = self.record(m)?.env;
        self.new_closure(main, env)
    }

    /// ExecuteModule ( ) of a module without top-level `await`
    /// (§16.2.1.6.5 step 9): runs the body.
    fn execute_module(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        let f = self.body(m)?;
        self.call(f, Value::UNDEFINED, &[]).map(|_| ())
    }

    /// ExecuteAsyncModule ( module ) (§16.2.1.5.3.3): the body (an async
    /// function body) runs to its first `await`; its promise's settling
    /// calls AsyncModuleExecutionFulfilled or ...Rejected.
    fn execute_async_module(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        // 3-6. Let capability be ! NewPromiseCapability(%Promise%); the two
        //    closures; PerformPromiseThen(capability.[[Promise]], ...).
        let on_fulfilled = self.closure_over(async_fulfilled, vec![id_value(m)])?;
        let on_rejected = self.closure_over(async_rejected, vec![id_value(m)])?;
        // 7. Perform ! module.ExecuteModule(capability): the body's own
        //    promise is the capability's.
        let f = self.body(m)?;
        let promise = self.call(f, Value::UNDEFINED, &[])?;
        self.then(promise, on_fulfilled, on_rejected)
    }

    /// GatherAvailableAncestors ( module, execList ) (§16.2.1.5.3.4).
    fn gather_available_ancestors(
        &mut self,
        m: ModuleId,
        exec: &mut Vec<ModuleId>,
    ) -> Result<(), Abrupt> {
        // 1. For each Cyclic Module Record m of module.[[AsyncParentModules]],
        let parents = self.record(m)?.async_parent_modules.clone();
        for p in parents {
            // a. If execList does not contain m and
            //    m.[[CycleRoot]].[[EvaluationError]] is empty, then
            let root = self.record(p)?.cycle_root.unwrap_or(p);
            if exec.contains(&p) || self.record(root)?.evaluation_error.is_some() {
                continue;
            }
            // v. Set m.[[PendingAsyncDependencies]] to ... - 1.
            let r = self.record_mut(p)?;
            r.pending_async_dependencies = r.pending_async_dependencies.saturating_sub(1);
            // vi. If m.[[PendingAsyncDependencies]] = 0, then 1. Append m to
            //     execList. 2. If m.[[HasTLA]] is false, perform
            //     GatherAvailableAncestors(m, execList).
            if r.pending_async_dependencies == 0 {
                exec.push(p);
                if !self.program(p)?.0.has_tla {
                    self.gather_available_ancestors(p, exec)?;
                }
            }
        }
        Ok(())
    }

    /// AsyncModuleExecutionFulfilled ( module ) (§16.2.1.5.3.5).
    fn async_module_execution_fulfilled(&mut self, m: ModuleId) -> Result<(), Abrupt> {
        // 1. If module.[[Status]] is evaluated, then a. Assert:
        //    module.[[EvaluationError]] is not empty. b. Return unused.
        if self.record(m)?.status == Status::Evaluated {
            return Ok(());
        }
        // 3-4. Set module.[[AsyncEvaluationOrder]] to done; set
        //    module.[[Status]] to evaluated.
        let r = self.record_mut(m)?;
        r.async_order = None;
        r.status = Status::Evaluated;
        // 5. If module.[[TopLevelCapability]] is not empty, then ... Call(
        //    module.[[TopLevelCapability]].[[Resolve]], undefined,
        //    « undefined »).
        if let Some(cap) = r.top_level_capability {
            self.call(cap.resolve, Value::UNDEFINED, &[Value::UNDEFINED])?;
        }
        // 6-7. Let execList be a new empty List. Perform
        //    GatherAvailableAncestors(module, execList).
        let mut exec = Vec::new();
        self.gather_available_ancestors(m, &mut exec)?;
        // 8. Let sortedExecList be ... sorted by [[AsyncEvaluationOrder]].
        let mut sorted = Vec::with_capacity(exec.len());
        for e in exec {
            sorted.push((self.record(e)?.async_order.unwrap_or(u64::MAX), e));
        }
        sorted.sort_unstable();
        // 10. For each Cyclic Module Record m of sortedExecList, do
        for (_, e) in sorted {
            // a. If m.[[Status]] is evaluated, then i. Assert:
            //    m.[[EvaluationError]] is not empty.
            if self.record(e)?.status == Status::Evaluated {
                continue;
            }
            if self.program(e)?.0.has_tla {
                // b. Else if m.[[HasTLA]] is true, then i. Perform
                //    ExecuteAsyncModule(m).
                self.execute_async_module(e)?;
            } else {
                // c. Else, i. Let result be m.ExecuteModule().
                match self.execute_module(e) {
                    // ii. If result is an abrupt completion, then 1. Perform
                    //     AsyncModuleExecutionRejected(m, result.[[Value]]).
                    Err(err) => {
                        let v = Self::thrown(err)?;
                        self.async_module_execution_rejected(e, v)?;
                    }
                    // iii. Else, 1-2. Set m.[[AsyncEvaluationOrder]] to done
                    //      and m.[[Status]] to evaluated. 3. If
                    //      m.[[TopLevelCapability]] is not empty, then ...
                    //      Call(...[[Resolve]], undefined, « undefined »).
                    Ok(()) => {
                        let r = self.record_mut(e)?;
                        r.async_order = None;
                        r.status = Status::Evaluated;
                        if let Some(cap) = r.top_level_capability {
                            self.call(cap.resolve, Value::UNDEFINED, &[Value::UNDEFINED])?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// AsyncModuleExecutionRejected ( module, error ) (§16.2.1.5.3.6).
    fn async_module_execution_rejected(&mut self, m: ModuleId, error: Value) -> Result<(), Abrupt> {
        // 1. If module.[[Status]] is evaluated, then ... Return unused.
        if self.record(m)?.status == Status::Evaluated {
            return Ok(());
        }
        // 5-7. Set module.[[EvaluationError]] to ThrowCompletion(error),
        //    module.[[Status]] to evaluated, [[AsyncEvaluationOrder]] to done.
        let r = self.record_mut(m)?;
        r.evaluation_error = Some(error);
        r.status = Status::Evaluated;
        r.async_order = None;
        let parents = r.async_parent_modules.clone();
        let cap = r.top_level_capability;
        // 9. If module.[[TopLevelCapability]] is not empty, then ... Call(
        //    module.[[TopLevelCapability]].[[Reject]], undefined, « error »).
        //    (Before the parents: leaf-to-root order, as the pinned Test262's
        //    top-level-await/rejection-order.js quotes the steps.)
        if let Some(cap) = cap {
            self.call(cap.reject, Value::UNDEFINED, &[error])?;
        }
        // 10. For each Cyclic Module Record m of module.[[AsyncParentModules]],
        //    perform AsyncModuleExecutionRejected(m, error).
        for p in parents {
            self.async_module_execution_rejected(p, error)?;
        }
        Ok(())
    }
}

impl ModuleRecord {
    fn new(kind: Kind, status: Status, requests: usize) -> ModuleRecord {
        ModuleRecord {
            kind,
            status,
            env: Value::UNDEFINED,
            namespace: Value::UNDEFINED,
            loaded: vec![None; requests],
            dfs_index: 0,
            dfs_ancestor_index: 0,
            evaluation_error: None,
            cycle_root: None,
            async_order: None,
            async_ever: false,
            pending_async_dependencies: 0,
            async_parent_modules: Vec::new(),
            top_level_capability: None,
            import_meta: Value::UNDEFINED,
        }
    }
}

/// The module a closure of [`Vm::closure_over`] was made over.
fn slot_module(vm: &Vm) -> Result<ModuleId, Abrupt> {
    vm.function_slot(0)
        .and_then(int)
        .ok_or(Abrupt::Internal("a module closure without its module"))
}

/// ExecuteAsyncModule's onFulfilled (§16.2.1.5.3.3 step 4).
fn async_fulfilled(vm: &mut Vm, _this: Value, _args: &[Value]) -> Result<Value, Abrupt> {
    let m = slot_module(vm)?;
    vm.async_module_execution_fulfilled(m)?;
    Ok(Value::UNDEFINED)
}

/// ExecuteAsyncModule's onRejected (§16.2.1.5.3.3 step 5).
fn async_rejected(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let m = slot_module(vm)?;
    let e = args.first().copied().unwrap_or(Value::UNDEFINED);
    vm.async_module_execution_rejected(m, e)?;
    Ok(Value::UNDEFINED)
}

/// ContinueDynamicImport's rejectedClosure (§16.2.1.11† step 4).
fn dynamic_rejected(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let reject = vm
        .function_slot(0)
        .ok_or(Abrupt::Internal("a closure without its slot"))?;
    let e = args.first().copied().unwrap_or(Value::UNDEFINED);
    vm.call(reject, Value::UNDEFINED, &[e])?;
    Ok(Value::UNDEFINED)
}

/// ContinueDynamicImport's linkAndEvaluateClosure (§16.2.1.11† step 6).
fn dynamic_link_and_evaluate(vm: &mut Vm, _this: Value, _args: &[Value]) -> Result<Value, Abrupt> {
    let m = slot_module(vm)?;
    let (Some(resolve), Some(reject)) = (vm.function_slot(1), vm.function_slot(2)) else {
        return Err(Abrupt::Internal("a closure without its slots"));
    };
    // a. Let link be Completion(module.Link()). b. If link is an abrupt
    //    completion, then i. Perform ! Call(promiseCapability.[[Reject]],
    //    undefined, « link.[[Value]] »). ii. Return NormalCompletion(undefined).
    if let Err(e) = vm.link_module(m) {
        let v = Vm::thrown(e)?;
        vm.call(reject, Value::UNDEFINED, &[v])?;
        return Ok(Value::UNDEFINED);
    }
    // c. Let evaluatePromise be module.Evaluate().
    let evaluated = vm.evaluate_module(m)?;
    // d-e. fulfilledClosure: Let namespace be GetModuleNamespace(module);
    //    Call(promiseCapability.[[Resolve]], undefined, « namespace »).
    let on_fulfilled = vm.closure_over(dynamic_fulfilled, vec![id_value(m), resolve])?;
    let on_rejected = vm.closure_over(dynamic_rejected, vec![reject])?;
    // g. Perform PerformPromiseThen(evaluatePromise, onFulfilled,
    //    onRejected).
    vm.then(evaluated, on_fulfilled, on_rejected)?;
    Ok(Value::UNDEFINED)
}

/// ContinueDynamicImport's fulfilledClosure (§16.2.1.11† step 6.d).
fn dynamic_fulfilled(vm: &mut Vm, _this: Value, _args: &[Value]) -> Result<Value, Abrupt> {
    let m = slot_module(vm)?;
    let resolve = vm
        .function_slot(1)
        .ok_or(Abrupt::Internal("a closure without its slot"))?;
    let ns = vm.module_namespace(m)?;
    vm.call(resolve, Value::UNDEFINED, &[ns])?;
    Ok(Value::UNDEFINED)
}
