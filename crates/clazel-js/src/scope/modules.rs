//! Modules (phase-7.md 7.8): the API's side of the VM's module records
//! (`clazel_js_vm::link`), and the trampolines that answer the VM's module
//! hooks with the [`Host`]'s.
//!
//! # The host is lent
//!
//! While one of its hooks runs, the host is out of the runtime's state
//! (`Scope::host_mut` is [`Error::Busy`]). A load the VM asks for meanwhile
//! (a host that finishes a load at once, whose module imports more) is
//! queued and given to the host when its hook returns, before the VM's call
//! returns: HostLoadImportedModule may finish later anyway (ECMA-262
//! §16.2.1.8), so the order is the host's to choose.

use core::any::Any;

use clazel_js_heap::value::Value;
use clazel_js_syntax::exec::parse;
use clazel_js_syntax::spec::SourceGoal;
use clazel_js_vm::compile::{CompileError, compile_module};
use clazel_js_vm::interp::{Abrupt, Vm};
use clazel_js_vm::link::{self, LoadToken, Status};
use clazel_js_vm::module::ModuleRequest as VmRequest;

use super::{Scope, ast_height};
use crate::code::{
    ImportAttribute, LoadPayload, Module, ModuleRequest, ModuleStatus, Realm, Referrer, Script,
    Source,
};
use crate::error::{Error, ErrorKind, Exception, Result};
use crate::host::{DefaultHost, Host};
use crate::state::{QueuedLoad, State, error_to_abrupt};
use crate::value::{Handle, Key, Local};

impl<'s> Scope<'s> {
    /// The API's value of module `id`.
    fn module(&self, id: u32) -> Module {
        Module::new(Handle::new(self.token(), self.vm.global()), id)
    }

    /// The VM's id of a module of this runtime.
    fn module_id(&self, module: &Module) -> Result<u32> {
        self.owns(module.as_handle().token())?;
        Ok(module.id())
    }

    /// `ParseModule`: compiles `source` as a module. The module is
    /// [`ModuleStatus::New`]; its imports are not resolved yet.
    pub fn parse_module(&mut self, realm: &Realm, source: Source<'_>) -> Result<Module> {
        self.check_deferred()?;
        self.check_realm(realm)?;
        // ParseModule (§16.2.1.6.1) step 1: ParseText(sourceText, Module).
        let points: Vec<u32> = source.text().chars().map(u32::from).collect();
        let ast = match parse(&points, SourceGoal::Module) {
            Ok(ast) => ast,
            Err(failure) => {
                let message = match failure {
                    clazel_js_syntax::api::ParseError::Syntax => "invalid module",
                    clazel_js_syntax::api::ParseError::TooDeep => "module nested too deeply",
                };
                return Err(self.throw_error(ErrorKind::SyntaxError, message));
            }
        };
        let limit = usize::try_from(self.state()?.limits.nesting_depth).unwrap_or(usize::MAX);
        if ast_height(&ast) > limit {
            return Err(self.throw_error(ErrorKind::SyntaxError, "module nested too deeply"));
        }
        // Steps 2 to 11: the module's entries and its code.
        let program = match compile_module(&ast, &points) {
            Ok(program) => program,
            Err(
                CompileError::NotYetCompiled { feature, .. }
                | CompileError::TooLarge(feature)
                | CompileError::Internal(feature),
            ) => return Err(Error::NotImplemented(feature)),
        };
        let id = self.vm.add_module(program);
        let id = self.run(id)?;
        if let Some(data) = source.into_host_defined() {
            self.state_mut()?.module_host_defined.insert(id, data);
        }
        Ok(self.module(id))
    }

    /// A synthetic module: one whose exports are set by the embedder, so a host
    /// can offer JSON modules, or wrap CommonJS, without engine changes.
    /// `evaluate` runs when the module is evaluated and sets the exports with
    /// [`Scope::set_synthetic_export`]; until then every export is
    /// `undefined`. The module is loaded (status
    /// [`ModuleStatus::Unlinked`]) from the start.
    pub fn new_synthetic_module(
        &mut self,
        realm: &Realm,
        export_names: &[&str],
        evaluate: impl for<'a> Fn(&mut Scope<'a>, &Module) -> Result<()> + Send + 'static,
    ) -> Result<Module> {
        self.check_deferred()?;
        self.check_realm(realm)?;
        let names = export_names
            .iter()
            .map(|name| name.encode_utf16().collect())
            .collect();
        let id = self.vm.add_synthetic_module(names);
        let id = self.run(id)?;
        self.state_mut()?
            .synthetic
            .insert(id, Some(Box::new(evaluate)));
        Ok(self.module(id))
    }

    /// `SetSyntheticModuleExport`: a `ReferenceError` for a name the module
    /// does not export.
    pub fn set_synthetic_export(
        &mut self,
        module: &Module,
        name: &str,
        value: Local<'_>,
    ) -> Result<()> {
        self.check_deferred()?;
        let id = self.module_id(module)?;
        let value = self.val(value)?;
        let name: Vec<u16> = name.encode_utf16().collect();
        let set = self.vm.set_synthetic_export(id, &name, value);
        self.run(set)
    }

    /// `LoadRequestedModules()`: asks the host, through
    /// [`Host::load_imported_module`], for every module `module` imports,
    /// then theirs. Returns a promise that settles when all are loaded or one
    /// failed.
    pub fn load_requested_modules(&mut self, module: &Module) -> Result<Local<'s>> {
        self.check_deferred()?;
        let id = self.module_id(module)?;
        let promise = self.vm.load_requested_modules(id);
        let promise = self.run(promise)?;
        Ok(self.lv(promise))
    }

    /// `FinishLoadingImportedModule`: the host's answer to one
    /// [`Host::load_imported_module`] request: the module, or the error to
    /// reject with. It consumes the payload.
    pub fn finish_loading_imported_module(
        &mut self,
        payload: LoadPayload,
        result: core::result::Result<Module, Exception>,
    ) -> Result<()> {
        self.check_deferred()?;
        let result = match result {
            Ok(module) => Ok(self.module_id(&module)?),
            Err(exception) => {
                self.owns(exception.value().token())?;
                Err(exception.value().value())
            }
        };
        let finished = self
            .vm
            .finish_loading_imported_module(payload.into_token(), result);
        self.run(finished)
    }

    /// `Link()`: resolves exports and creates bindings. Needs every import
    /// loaded, so call it after the promise from
    /// [`Scope::load_requested_modules`] has fulfilled. A link error is a
    /// thrown `SyntaxError`.
    pub fn link(&mut self, module: &Module) -> Result<()> {
        self.check_deferred()?;
        let id = self.module_id(module)?;
        let linked = self.vm.link_module(id);
        self.run(linked)
    }

    /// `Evaluate()`: runs the module and its imports, returning a promise that
    /// settles when evaluation (including top-level `await`) has finished.
    pub fn evaluate_module(&mut self, module: &Module) -> Result<Local<'s>> {
        self.check_deferred()?;
        let id = self.module_id(module)?;
        let promise = self.vm.evaluate_module(id);
        let promise = self.run(promise)?;
        Ok(self.lv(promise))
    }

    /// `GetModuleNamespace`: the module's namespace object. The module must be
    /// linked ([`Error::WrongType`] otherwise).
    pub fn module_namespace(&mut self, module: &Module) -> Result<Local<'s>> {
        self.check_deferred()?;
        if matches!(
            self.module_status(module)?,
            ModuleStatus::New | ModuleStatus::Unlinked | ModuleStatus::Linking
        ) {
            return Err(Error::WrongType("a linked module"));
        }
        let id = self.module_id(module)?;
        let namespace = self.vm.module_namespace(id);
        let namespace = self.run(namespace)?;
        Ok(self.lv(namespace))
    }

    /// The module's status.
    pub fn module_status(&self, module: &Module) -> Result<ModuleStatus> {
        let id = self.module_id(module)?;
        let status = self.vm.module_status(id).map_err(|_| Error::WrongRuntime)?;
        Ok(match status {
            Status::New => ModuleStatus::New,
            Status::Unlinked => ModuleStatus::Unlinked,
            Status::Linking => ModuleStatus::Linking,
            Status::Linked => ModuleStatus::Linked,
            Status::Evaluating => ModuleStatus::Evaluating,
            Status::EvaluatingAsync => ModuleStatus::EvaluatingAsync,
            Status::Evaluated => ModuleStatus::Evaluated,
        })
    }

    /// The data attached to a script, module or realm by whoever made it.
    pub fn host_defined(&self, referrer: Referrer<'_>) -> Result<Option<&(dyn Any + Send)>> {
        match referrer {
            Referrer::Script(script) => {
                self.owns(script.as_handle().token())?;
                Ok(self
                    .state()?
                    .script_host_defined
                    .get(&script.main())
                    .map(|data| &**data))
            }
            Referrer::Realm(realm) => self.realm_host_defined(realm),
            Referrer::Module(module) => {
                let id = self.module_id(module)?;
                Ok(self
                    .state()?
                    .module_host_defined
                    .get(&id)
                    .map(|data| &**data))
            }
        }
    }

    /// Gives one load to the host's [`Host::load_imported_module`].
    fn host_load(&mut self, host: &mut dyn Host, load: QueuedLoad) -> Result<()> {
        let text = |units: &[u16]| String::from_utf16_lossy(units);
        let request = ModuleRequest {
            specifier: text(&load.request.specifier),
            attributes: load
                .request
                .attributes
                .iter()
                .map(|a| ImportAttribute {
                    key: text(&a.key),
                    value: text(&a.value),
                })
                .collect(),
        };
        let payload = LoadPayload::new(load.token);
        match load.referrer {
            link::Referrer::Script(main) => {
                let script = Script::new(Handle::new(self.token(), self.vm.global()), main);
                host.load_imported_module(self, Referrer::Script(&script), &request, payload)
            }
            link::Referrer::Module(id) => {
                let module = self.module(id);
                host.load_imported_module(self, Referrer::Module(&module), &request, payload)
            }
            link::Referrer::Realm => {
                let realm = self.realm();
                host.load_imported_module(self, Referrer::Realm(&realm), &request, payload)
            }
        }
    }

    /// HostGetImportMetaProperties and HostFinalizeImportMeta (ECMA-262
    /// §13.3.12.1 step 4.b to 4.e).
    fn host_import_meta(&mut self, host: &mut dyn Host, id: u32, meta: Value) -> Result<()> {
        let module = self.module(id);
        let meta = self.lv(meta);
        // b. Let importMetaValues be HostGetImportMetaProperties(module).
        let values = host.get_import_meta_properties(self, &module)?;
        // c. For each Record { [[Key]], [[Value]] } p of importMetaValues,
        //    Perform ! CreateDataPropertyOrThrow(importMeta, p.[[Key]],
        //    p.[[Value]]). (The object is new, ordinary and extensible, with
        //    a null prototype, so [[Set]] creates the same property.)
        for (key, value) in values {
            self.set(meta, Key::from(key.as_str()), value)?;
        }
        // d. Perform HostFinalizeImportMeta(importMeta, module).
        host.finalize_import_meta(self, meta, &module)
    }
}

/// Takes the host out of the runtime's state for one of its hooks.
fn lend_host(vm: &mut Vm) -> core::result::Result<(usize, Box<dyn Host>), Abrupt> {
    let state = vm
        .embedder_mut::<State>()
        .ok_or(Abrupt::Internal("no runtime state"))?;
    let host = core::mem::replace(&mut state.host, Box::new(DefaultHost::new()));
    state.host_lent = true;
    Ok((state.id, host))
}

/// Puts the host back.
fn return_host(vm: &mut Vm, host: Box<dyn Host>) {
    if let Some(state) = vm.embedder_mut::<State>() {
        state.host = host;
        state.host_lent = false;
    }
}

/// The VM's HostLoadImportedModule (`Vm::set_load_hook`).
pub(crate) fn load_trampoline(
    vm: &mut Vm,
    referrer: link::Referrer,
    request: &VmRequest,
    token: LoadToken,
) -> core::result::Result<(), Abrupt> {
    let load = QueuedLoad {
        referrer,
        request: request.clone(),
        token,
    };
    let state = vm
        .embedder_mut::<State>()
        .ok_or(Abrupt::Internal("no runtime state"))?;
    if state.host_lent {
        state.queued_loads.push(load);
        return Ok(());
    }
    let mut next = Some(load);
    while let Some(load) = next {
        let (runtime, mut host) = lend_host(vm)?;
        let result = {
            let mut scope = Scope::new(vm, runtime);
            scope.host_load(&mut *host, load)
        };
        return_host(vm, host);
        result.map_err(|error| error_to_abrupt(vm, error))?;
        next = vm.embedder_mut::<State>().and_then(|state| {
            (!state.queued_loads.is_empty()).then(|| state.queued_loads.remove(0))
        });
    }
    Ok(())
}

/// The VM's HostGetImportMetaProperties and HostFinalizeImportMeta
/// (`Vm::set_import_meta_hook`).
pub(crate) fn import_meta_trampoline(
    vm: &mut Vm,
    module: u32,
    meta: Value,
) -> core::result::Result<(), Abrupt> {
    if vm.embedder::<State>().is_some_and(|state| state.host_lent) {
        return Err(error_to_abrupt(vm, Error::Busy));
    }
    let (runtime, mut host) = lend_host(vm)?;
    let result = {
        let mut scope = Scope::new(vm, runtime);
        scope.host_import_meta(&mut *host, module, meta)
    };
    return_host(vm, host);
    result.map_err(|error| error_to_abrupt(vm, error))
}

/// The VM's synthetic module evaluation steps (`Vm::set_synthetic_hook`).
pub(crate) fn synthetic_trampoline(vm: &mut Vm, module: u32) -> core::result::Result<(), Abrupt> {
    let (runtime, steps) = {
        let state = vm
            .embedder_mut::<State>()
            .ok_or(Abrupt::Internal("no runtime state"))?;
        let steps = state.synthetic.get_mut(&module).and_then(Option::take);
        (state.id, steps)
    };
    let Some(steps) = steps else {
        return Ok(());
    };
    let result = {
        let mut scope = Scope::new(vm, runtime);
        let m = scope.module(module);
        steps(&mut scope, &m)
    };
    if let Some(slot) = vm
        .embedder_mut::<State>()
        .and_then(|state| state.synthetic.get_mut(&module))
    {
        *slot = Some(steps);
    }
    result.map_err(|error| error_to_abrupt(vm, error))
}
