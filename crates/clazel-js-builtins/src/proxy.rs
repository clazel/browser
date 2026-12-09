//! `Proxy` (§28.2†): the constructor and `Proxy.revocable`. The Proxy exotic
//! object itself, its internal methods and ProxyCreate are the VM's
//! (`clazel_js_vm::proxy`).

use crate::util::{arg, define, method};
use clazel_js_heap::shape::Attrs;
use clazel_js_heap::value::Value;
use clazel_js_vm::interp::{Abrupt, Vm};

/// The attributes of `Proxy` on the global object and of the methods: writable,
/// configurable, not enumerable (§17†).
const METHOD: Attrs = Attrs(Attrs::WRITABLE | Attrs::CONFIGURABLE);

/// Installs `Proxy`. The constructor has no `prototype` property
/// (§28.2.2†: "The Proxy constructor ... does not have a "prototype"
/// property because Proxy objects do not have a [[Prototype]] internal slot
/// that requires initialization").
///
/// # Errors
/// As [`crate::install`].
pub fn install(vm: &mut Vm) -> Result<(), Abrupt> {
    let ctor = vm.new_native_constructor("Proxy", 2, proxy)?;
    method(vm, ctor, "revocable", 2, revocable)?;
    let g = vm.global();
    define(vm, g, "Proxy", ctor, METHOD)
}

/// `Proxy ( target, handler )`, §28.2.1.1†:
/// 1. If NewTarget is undefined, throw a TypeError exception.
/// 2. Return ? ProxyCreate(target, handler).
fn proxy(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    if vm.new_target() == Value::UNDEFINED {
        return Err(vm.type_error("Constructor Proxy requires 'new'"));
    }
    vm.proxy_create(arg(args, 0), arg(args, 1))
}

/// `Proxy.revocable ( target, handler )`, §28.2.2.1†:
/// 1. Let proxy be ? ProxyCreate(target, handler).
/// 2. Let revokerClosure be a new Abstract Closure (`revoke` below).
/// 3. Let revoker be CreateBuiltinFunction(revokerClosure, 0, "", «
///    [[RevocableProxy]] »).
/// 4. Set revoker.[[RevocableProxy]] to proxy.
/// 5. Let result be OrdinaryObjectCreate(%Object.prototype%).
/// 6. Perform ! CreateDataPropertyOrThrow(result, "proxy", proxy).
/// 7. Perform ! CreateDataPropertyOrThrow(result, "revoke", revoker).
/// 8. Return result.
fn revocable(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let p = vm.proxy_create(arg(args, 0), arg(args, 1))?;
    let revoker = vm.new_native("", 0, revoke)?;
    vm.set_function_slots(revoker, vec![p]);
    let result = vm.new_object()?;
    let kp = vm.heap_mut().intern_str("proxy")?;
    vm.create_data_property_or_throw(result, kp, p)?;
    let kr = vm.heap_mut().intern_str("revoke")?;
    vm.create_data_property_or_throw(result, kr, revoker)?;
    Ok(result)
}

/// The revoker's closure (§28.2.2.1† step 2):
/// a. Let F be the active function object.
/// b. Let p be F.[[RevocableProxy]].
/// c. If p is null, return undefined.
/// d. Set F.[[RevocableProxy]] to null.
/// e. (Assert: p is a Proxy exotic object.)
/// f. Set p.[[ProxyTarget]] to null.
/// g. Set p.[[ProxyHandler]] to null.
/// h. Return undefined.
fn revoke(vm: &mut Vm, _this: Value, _args: &[Value]) -> Result<Value, Abrupt> {
    let p = vm.function_slot(0).unwrap_or(Value::NULL);
    if p == Value::NULL {
        return Ok(Value::UNDEFINED);
    }
    vm.set_function_slot(0, Value::NULL);
    vm.proxy_revoke(p);
    Ok(Value::UNDEFINED)
}
