//! The Proxy exotic object, ECMA-262 §10.5† (phase-7.md 7.0(b): Proxy and
//! Reflect are in the language scope).
//!
//! Each internal method follows its section step by step, the trap's result
//! checked against the target's invariants as the standard lists them. A
//! proxy is an [`ObjKind::Proxy`] cell: `[[ProxyTarget]]` and
//! `[[ProxyHandler]]` (both `null` once revoked), and whether ProxyCreate
//! gave it `[[Call]]` and `[[Construct]]`.
//!
//! Steps 1 to 3 of every method ("Perform ? ValidateNonRevokedProxy(O). Let
//! target be O.[[ProxyTarget]]. Let handler be O.[[ProxyHandler]].") are
//! [`Vm::proxy_parts`]; step 4, "Let trap be ? GetMethod(handler, name)", is
//! [`Vm::proxy_trap`]. Section numbers marked † are from memory (phase-7.md's
//! convention).

use crate::heap::{MAX_PROTO_DEPTH, ObjKind};
use crate::interp::{Abrupt, Vm};
use crate::props::PropDesc;
use clazel_js_heap::string::Key;
use clazel_js_heap::value::Value;
use std::collections::HashSet;

impl Vm {
    /// ProxyCreate ( target, handler ), §10.5.14†:
    /// 1. If target is not an Object, throw a TypeError exception.
    /// 2. If handler is not an Object, throw a TypeError exception.
    /// 3. Let P be MakeBasicObject(« [[ProxyHandler]], [[ProxyTarget]] »).
    /// 4. Set P's essential internal methods, except for [[Call]] and
    ///    [[Construct]], to the definitions specified in 10.5.
    /// 5. If IsCallable(target) is true, then a. Set P.[[Call]] as specified
    ///    in 10.5.12. b. If IsConstructor(target) is true, then i. Set
    ///    P.[[Construct]] as specified in 10.5.13.
    /// 6. Set P.[[ProxyTarget]] to target.
    /// 7. Set P.[[ProxyHandler]] to handler.
    /// 8. Return P.
    ///
    /// # Errors
    /// The `TypeError`s above, [`Abrupt::OutOfMemory`].
    pub fn proxy_create(&mut self, target: Value, handler: Value) -> Result<Value, Abrupt> {
        if !self.heap.is_object(target) {
            return Err(self.type_error("Cannot create proxy with a non-object as target"));
        }
        if !self.heap.is_object(handler) {
            return Err(self.type_error("Cannot create proxy with a non-object as handler"));
        }
        let call = self.heap.is_callable(target);
        let construct = call && self.is_constructor(target);
        Ok(self.heap.new_object(
            Value::NULL,
            ObjKind::Proxy {
                target,
                handler,
                call,
                construct,
            },
        )?)
    }

    /// Revokes a proxy (the revoke function of Proxy.revocable, §28.2.2.1.1†
    /// step 5: "Set p.[[ProxyTarget]] to null. Set p.[[ProxyHandler]] to
    /// null.").
    pub fn proxy_revoke(&mut self, p: Value) {
        if let Some(o) = self.heap.obj_mut(p)
            && let ObjKind::Proxy {
                call, construct, ..
            } = o.kind
        {
            o.kind = ObjKind::Proxy {
                target: Value::NULL,
                handler: Value::NULL,
                call,
                construct,
            };
        }
    }

    /// Whether `v` is a Proxy exotic object.
    #[must_use]
    pub fn is_proxy(&self, v: Value) -> bool {
        matches!(self.kind_of(v), Some(ObjKind::Proxy { .. }))
    }

    /// ValidateNonRevokedProxy ( proxy ), §10.5.15†, and the target and
    /// handler: "1. If proxy.[[ProxyTarget]] is null, throw a TypeError
    /// exception. 2. (Assert: proxy.[[ProxyHandler]] is not null.) 3. Return
    /// unused."
    ///
    /// # Errors
    /// A `TypeError` for a revoked proxy.
    pub fn proxy_parts(&mut self, o: Value) -> Result<(Value, Value), Abrupt> {
        match self.kind_of(o) {
            Some(ObjKind::Proxy {
                target, handler, ..
            }) if target != Value::NULL => Ok((target, handler)),
            Some(ObjKind::Proxy { .. }) => {
                Err(self.type_error("Cannot perform an operation on a revoked proxy"))
            }
            _ => Err(Abrupt::Internal("proxy method on a non-proxy")),
        }
    }

    /// GetMethod ( handler, name ), §7.3.11†: 1. Let func be ? GetV(V, P).
    /// 2. If func is either undefined or null, return undefined. 3. If
    /// IsCallable(func) is false, throw a TypeError exception. 4. Return func.
    fn proxy_trap(&mut self, handler: Value, name: &str) -> Result<Option<Value>, Abrupt> {
        let k = self.heap.intern_str(name)?;
        let func = self.get_value(handler, k)?;
        if func == Value::UNDEFINED || func == Value::NULL {
            return Ok(None);
        }
        if !self.heap.is_callable(func) {
            return Err(self.type_error(&format!("proxy trap '{name}' is not a function")));
        }
        Ok(Some(func))
    }

    fn proxy_fail(&mut self, trap: &str, why: &str) -> Abrupt {
        self.type_error(&format!("'{trap}' on proxy: {why}"))
    }

    /// `[[GetPrototypeOf]] ( )`, §10.5.1†:
    /// 4. Let trap be ? GetMethod(handler, "getPrototypeOf").
    /// 5. If trap is undefined, then a. Return ? target.[[GetPrototypeOf]]().
    /// 6. Let handlerProto be ? Call(trap, handler, « target »).
    /// 7. If handlerProto is not an Object and handlerProto is not null, throw a
    ///    TypeError exception.
    /// 8. Let extensibleTarget be ? IsExtensible(target).
    /// 9. If extensibleTarget is true, return handlerProto.
    /// 10. Let targetProto be ? target.[[GetPrototypeOf]]().
    /// 11. If SameValue(handlerProto, targetProto) is false, throw a TypeError
    ///     exception.
    /// 12. Return handlerProto.
    pub(crate) fn proxy_get_prototype_of(&mut self, o: Value) -> Result<Value, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "getPrototypeOf")? else {
            return self.get_prototype_of(target);
        };
        let handler_proto = self.call(trap, handler, &[target])?;
        if !self.heap.is_object(handler_proto) && handler_proto != Value::NULL {
            return Err(self.proxy_fail("getPrototypeOf", "trap returned neither object nor null"));
        }
        if self.is_extensible_object(target)? {
            return Ok(handler_proto);
        }
        let target_proto = self.get_prototype_of(target)?;
        if !self.same_value(handler_proto, target_proto) {
            return Err(self.proxy_fail(
                "getPrototypeOf",
                "proxy target is non-extensible but the trap did not return its actual prototype",
            ));
        }
        Ok(handler_proto)
    }

    /// `[[SetPrototypeOf]] ( V )`, §10.5.2†:
    /// 4. Let trap be ? GetMethod(handler, "setPrototypeOf").
    /// 5. If trap is undefined, then a. Return ? target.[[SetPrototypeOf]](V).
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, V
    ///    »)).
    /// 7. If booleanTrapResult is false, return false.
    /// 8. Let extensibleTarget be ? IsExtensible(target).
    /// 9. If extensibleTarget is true, return true.
    /// 10. Let targetProto be ? target.[[GetPrototypeOf]]().
    /// 11. If SameValue(V, targetProto) is false, throw a TypeError exception.
    /// 12. Return true.
    pub(crate) fn proxy_set_prototype_of(&mut self, o: Value, v: Value) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "setPrototypeOf")? else {
            return self.set_prototype_of(target, v);
        };
        let r = self.call(trap, handler, &[target, v])?;
        if !self.to_boolean(r) {
            return Ok(false);
        }
        if self.is_extensible_object(target)? {
            return Ok(true);
        }
        let target_proto = self.get_prototype_of(target)?;
        if !self.same_value(v, target_proto) {
            return Err(self.proxy_fail(
                "setPrototypeOf",
                "trap returned truish for setting a new prototype on the non-extensible proxy target",
            ));
        }
        Ok(true)
    }

    /// `[[IsExtensible]] ( )`, §10.5.3†:
    /// 4. Let trap be ? GetMethod(handler, "isExtensible").
    /// 5. If trap is undefined, then a. Return ? IsExtensible(target).
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target »)).
    /// 7. Let targetResult be ? IsExtensible(target).
    /// 8. If booleanTrapResult is not targetResult, throw a TypeError
    ///    exception.
    /// 9. Return booleanTrapResult.
    pub(crate) fn proxy_is_extensible(&mut self, o: Value) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "isExtensible")? else {
            return self.is_extensible_object(target);
        };
        let r = self.call(trap, handler, &[target])?;
        let result = self.to_boolean(r);
        let target_result = self.is_extensible_object(target)?;
        if result != target_result {
            return Err(self.proxy_fail(
                "isExtensible",
                "trap result does not reflect extensibility of proxy target",
            ));
        }
        Ok(result)
    }

    /// `[[PreventExtensions]] ( )`, §10.5.4†:
    /// 4. Let trap be ? GetMethod(handler, "preventExtensions").
    /// 5. If trap is undefined, then a. Return ? target.[[PreventExtensions]]().
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target »)).
    /// 7. If booleanTrapResult is true, then a. Let extensibleTarget be ?
    ///    IsExtensible(target). b. If extensibleTarget is true, throw a
    ///    TypeError exception.
    /// 8. Return booleanTrapResult.
    pub(crate) fn proxy_prevent_extensions(&mut self, o: Value) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "preventExtensions")? else {
            return self.prevent_extensions(target);
        };
        let r = self.call(trap, handler, &[target])?;
        let result = self.to_boolean(r);
        if result && self.is_extensible_object(target)? {
            return Err(self.proxy_fail(
                "preventExtensions",
                "trap returned truish but the proxy target is extensible",
            ));
        }
        Ok(result)
    }

    /// `[[GetOwnProperty]] ( P )`, §10.5.5†:
    /// 4. Let trap be ? GetMethod(handler, "getOwnPropertyDescriptor").
    /// 5. If trap is undefined, then a. Return ? target.[[GetOwnProperty]](P).
    /// 6. Let trapResultObj be ? Call(trap, handler, « target, P »).
    /// 7. If trapResultObj is not an Object and trapResultObj is not
    ///    undefined, throw a TypeError exception.
    /// 8. Let targetDesc be ? target.[[GetOwnProperty]](P).
    /// 9. If trapResultObj is undefined, then
    ///    a. If targetDesc is undefined, return undefined.
    ///    b. If targetDesc.[[Configurable]] is false, throw a TypeError
    ///       exception.
    ///    c. Let extensibleTarget be ? IsExtensible(target).
    ///    d. If extensibleTarget is false, throw a TypeError exception.
    ///    e. Return undefined.
    /// 10. Let extensibleTarget be ? IsExtensible(target).
    /// 11. Let resultDesc be ? ToPropertyDescriptor(trapResultObj).
    /// 12. Call CompletePropertyDescriptor(resultDesc).
    /// 13. Let valid be IsCompatiblePropertyDescriptor(extensibleTarget,
    ///     resultDesc, targetDesc).
    /// 14. If valid is false, throw a TypeError exception.
    /// 15. If resultDesc.[[Configurable]] is false, then
    ///     a. If targetDesc is undefined or targetDesc.[[Configurable]] is
    ///        true, then i. Throw a TypeError exception.
    ///     b. If resultDesc has a [[Writable]] field and resultDesc.[[Writable]]
    ///        is false, then i. (Assert: targetDesc has a [[Writable]] field.)
    ///        ii. If targetDesc.[[Writable]] is true, throw a TypeError
    ///        exception.
    /// 16. Return resultDesc.
    pub(crate) fn proxy_get_own_property(
        &mut self,
        o: Value,
        p: Key,
    ) -> Result<Option<PropDesc>, Abrupt> {
        const TRAP: &str = "getOwnPropertyDescriptor";
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, TRAP)? else {
            return self.own_property_descriptor(target, p);
        };
        let pv = self.key_value(p)?;
        let trap_result_obj = self.call(trap, handler, &[target, pv])?;
        if !self.heap.is_object(trap_result_obj) && trap_result_obj != Value::UNDEFINED {
            return Err(self.proxy_fail(TRAP, "trap returned neither object nor undefined"));
        }
        let target_desc = self.own_property_descriptor(target, p)?;
        if trap_result_obj == Value::UNDEFINED {
            let Some(td) = target_desc else {
                return Ok(None);
            };
            if td.configurable == Some(false) {
                return Err(self.proxy_fail(
                    TRAP,
                    "trap returned undefined for a property which is non-configurable in the proxy target",
                ));
            }
            if !self.is_extensible_object(target)? {
                return Err(self.proxy_fail(
                    TRAP,
                    "trap returned undefined for a property which exists in the non-extensible proxy target",
                ));
            }
            return Ok(None);
        }
        let extensible_target = self.is_extensible_object(target)?;
        let result_desc = self.to_property_descriptor(trap_result_obj)?;
        let result_desc = Vm::complete_property_descriptor(result_desc);
        if !self.is_compatible_property_descriptor(
            extensible_target,
            &result_desc,
            target_desc.as_ref(),
        ) {
            return Err(self.proxy_fail(
                TRAP,
                "trap returned a descriptor incompatible with the existing property in the proxy target",
            ));
        }
        if result_desc.configurable == Some(false) {
            match target_desc {
                None => {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap reported non-configurability for a property which is missing in the proxy target",
                    ));
                }
                Some(td) if td.configurable == Some(true) => {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap reported non-configurability for a property which is configurable in the proxy target",
                    ));
                }
                Some(td) => {
                    if result_desc.writable == Some(false) && td.writable == Some(true) {
                        return Err(self.proxy_fail(
                            TRAP,
                            "trap reported non-configurable and writable for a property which is non-configurable, non-writable in the proxy target",
                        ));
                    }
                }
            }
        }
        Ok(Some(result_desc))
    }

    /// `[[DefineOwnProperty]] ( P, Desc )`, §10.5.6†:
    /// 4. Let trap be ? GetMethod(handler, "defineProperty").
    /// 5. If trap is undefined, then a. Return ? target.[[DefineOwnProperty]](P,
    ///    Desc).
    /// 6. Let descObj be FromPropertyDescriptor(Desc).
    /// 7. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P,
    ///    descObj »)).
    /// 8. If booleanTrapResult is false, return false.
    /// 9. Let targetDesc be ? target.[[GetOwnProperty]](P).
    /// 10. Let extensibleTarget be ? IsExtensible(target).
    /// 11. If Desc has a [[Configurable]] field and Desc.[[Configurable]] is
    ///     false, then a. Let settingConfigFalse be true.
    /// 12. Else, a. Let settingConfigFalse be false.
    /// 13. If targetDesc is undefined, then a. If extensibleTarget is false,
    ///     throw a TypeError exception. b. If settingConfigFalse is true,
    ///     throw a TypeError exception.
    /// 14. Else, a. If IsCompatiblePropertyDescriptor(extensibleTarget, Desc,
    ///     targetDesc) is false, throw a TypeError exception. b. If
    ///     settingConfigFalse is true and targetDesc.[[Configurable]] is true,
    ///     throw a TypeError exception. c. If IsDataDescriptor(targetDesc) is
    ///     true, targetDesc.[[Configurable]] is false, and
    ///     targetDesc.[[Writable]] is true, then i. If Desc has a [[Writable]]
    ///     field and Desc.[[Writable]] is false, throw a TypeError exception.
    /// 15. Return true.
    pub(crate) fn proxy_define_own_property(
        &mut self,
        o: Value,
        p: Key,
        desc: &PropDesc,
    ) -> Result<bool, Abrupt> {
        const TRAP: &str = "defineProperty";
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, TRAP)? else {
            return self.define_own_property(target, p, desc);
        };
        let desc_obj = self.from_property_descriptor(Some(*desc))?;
        let pv = self.key_value(p)?;
        let r = self.call(trap, handler, &[target, pv, desc_obj])?;
        if !self.to_boolean(r) {
            return Ok(false);
        }
        let target_desc = self.own_property_descriptor(target, p)?;
        let extensible_target = self.is_extensible_object(target)?;
        let setting_config_false = desc.configurable == Some(false);
        match target_desc {
            None => {
                if !extensible_target {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap returned truish for adding a property to the non-extensible proxy target",
                    ));
                }
                if setting_config_false {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap returned truish for defining a non-configurable property which is missing in the proxy target",
                    ));
                }
            }
            Some(td) => {
                if !self.is_compatible_property_descriptor(extensible_target, desc, Some(&td)) {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap returned truish for adding a property that is incompatible with the existing property in the proxy target",
                    ));
                }
                if setting_config_false && td.configurable == Some(true) {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap returned truish for defining a non-configurable property which is configurable in the proxy target",
                    ));
                }
                if td.is_data()
                    && td.configurable == Some(false)
                    && td.writable == Some(true)
                    && desc.writable == Some(false)
                {
                    return Err(self.proxy_fail(
                        TRAP,
                        "trap returned truish for defining a non-configurable property as non-writable which is writable in the proxy target",
                    ));
                }
            }
        }
        Ok(true)
    }

    /// `[[HasProperty]] ( P )`, §10.5.7†:
    /// 4. Let trap be ? GetMethod(handler, "has").
    /// 5. If trap is undefined, then a. Return ? target.[[HasProperty]](P).
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P
    ///    »)).
    /// 7. If booleanTrapResult is false, then a. Let targetDesc be ?
    ///    target.[[GetOwnProperty]](P). b. If targetDesc is not undefined, then
    ///    i. If targetDesc.[[Configurable]] is false, throw a TypeError
    ///    exception. ii. Let extensibleTarget be ? IsExtensible(target). iii.
    ///    If extensibleTarget is false, throw a TypeError exception.
    /// 8. Return booleanTrapResult.
    pub(crate) fn proxy_has(&mut self, o: Value, p: Key) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "has")? else {
            return self.has_property(target, p);
        };
        let pv = self.key_value(p)?;
        let r = self.call(trap, handler, &[target, pv])?;
        let result = self.to_boolean(r);
        if !result && let Some(td) = self.own_property_descriptor(target, p)? {
            if td.configurable == Some(false) {
                return Err(self.proxy_fail(
                    "has",
                    "trap returned falsish for a property which exists non-configurable in the proxy target",
                ));
            }
            if !self.is_extensible_object(target)? {
                return Err(self.proxy_fail(
                    "has",
                    "trap returned falsish for a property but the proxy target is not extensible",
                ));
            }
        }
        Ok(result)
    }

    /// `[[Get]] ( P, Receiver )`, §10.5.8†:
    /// 4. Let trap be ? GetMethod(handler, "get").
    /// 5. If trap is undefined, then a. Return ? target.[[Get]](P, Receiver).
    /// 6. Let trapResult be ? Call(trap, handler, « target, P, Receiver »).
    /// 7. Let targetDesc be ? target.[[GetOwnProperty]](P).
    /// 8. If targetDesc is not undefined and targetDesc.[[Configurable]] is
    ///    false, then a. If IsDataDescriptor(targetDesc) is true and
    ///    targetDesc.[[Writable]] is false, then i. If SameValue(trapResult,
    ///    targetDesc.[[Value]]) is false, throw a TypeError exception. b. If
    ///    IsAccessorDescriptor(targetDesc) is true and targetDesc.[[Get]] is
    ///    undefined, then i. If trapResult is not undefined, throw a TypeError
    ///    exception.
    /// 9. Return trapResult.
    pub(crate) fn proxy_get(&mut self, o: Value, p: Key, receiver: Value) -> Result<Value, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "get")? else {
            return self.internal_get(target, p, receiver);
        };
        let pv = self.key_value(p)?;
        let trap_result = self.call(trap, handler, &[target, pv, receiver])?;
        if let Some(td) = self.own_property_descriptor(target, p)?
            && td.configurable == Some(false)
        {
            if td.is_data()
                && td.writable == Some(false)
                && !self.same_value(trap_result, td.value.unwrap_or(Value::UNDEFINED))
            {
                return Err(self.proxy_fail(
                    "get",
                    "the proxy target has a non-configurable, non-writable data property and the trap did not return its actual value",
                ));
            }
            if td.is_accessor()
                && td.get.unwrap_or(Value::UNDEFINED) == Value::UNDEFINED
                && trap_result != Value::UNDEFINED
            {
                return Err(self.proxy_fail(
                    "get",
                    "the proxy target has a non-configurable accessor property without a getter and the trap did not return undefined",
                ));
            }
        }
        Ok(trap_result)
    }

    /// `[[Set]] ( P, V, Receiver )`, §10.5.9†:
    /// 4. Let trap be ? GetMethod(handler, "set").
    /// 5. If trap is undefined, then a. Return ? target.[[Set]](P, V, Receiver).
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P,
    ///    V, Receiver »)).
    /// 7. If booleanTrapResult is false, return false.
    /// 8. Let targetDesc be ? target.[[GetOwnProperty]](P).
    /// 9. If targetDesc is not undefined and targetDesc.[[Configurable]] is
    ///    false, then a. If IsDataDescriptor(targetDesc) is true and
    ///    targetDesc.[[Writable]] is false, then i. If SameValue(V,
    ///    targetDesc.[[Value]]) is false, throw a TypeError exception. b. If
    ///    IsAccessorDescriptor(targetDesc) is true, then i. If
    ///    targetDesc.[[Set]] is undefined, throw a TypeError exception.
    /// 10. Return true.
    pub(crate) fn proxy_set(
        &mut self,
        o: Value,
        p: Key,
        v: Value,
        receiver: Value,
    ) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "set")? else {
            return self.internal_set(target, p, v, receiver);
        };
        let pv = self.key_value(p)?;
        let r = self.call(trap, handler, &[target, pv, v, receiver])?;
        if !self.to_boolean(r) {
            return Ok(false);
        }
        if let Some(td) = self.own_property_descriptor(target, p)?
            && td.configurable == Some(false)
        {
            if td.is_data()
                && td.writable == Some(false)
                && !self.same_value(v, td.value.unwrap_or(Value::UNDEFINED))
            {
                return Err(self.proxy_fail(
                    "set",
                    "trap returned truish for a property which exists in the proxy target as a non-configurable and non-writable data property with a different value",
                ));
            }
            if td.is_accessor() && td.set.unwrap_or(Value::UNDEFINED) == Value::UNDEFINED {
                return Err(self.proxy_fail(
                    "set",
                    "trap returned truish for a property which exists in the proxy target as a non-configurable accessor property without a setter",
                ));
            }
        }
        Ok(true)
    }

    /// `[[Delete]] ( P )`, §10.5.10†:
    /// 4. Let trap be ? GetMethod(handler, "deleteProperty").
    /// 5. If trap is undefined, then a. Return ? target.[[Delete]](P).
    /// 6. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P
    ///    »)).
    /// 7. If booleanTrapResult is false, return false.
    /// 8. Let targetDesc be ? target.[[GetOwnProperty]](P).
    /// 9. If targetDesc is undefined, return true.
    /// 10. If targetDesc.[[Configurable]] is false, throw a TypeError
    ///     exception.
    /// 11. Let extensibleTarget be ? IsExtensible(target).
    /// 12. If extensibleTarget is false, throw a TypeError exception.
    /// 13. Return true.
    pub(crate) fn proxy_delete(&mut self, o: Value, p: Key) -> Result<bool, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "deleteProperty")? else {
            return self.delete_property(target, p);
        };
        let pv = self.key_value(p)?;
        let r = self.call(trap, handler, &[target, pv])?;
        if !self.to_boolean(r) {
            return Ok(false);
        }
        let Some(td) = self.own_property_descriptor(target, p)? else {
            return Ok(true);
        };
        if td.configurable == Some(false) {
            return Err(self.proxy_fail(
                "deleteProperty",
                "trap returned truish for a property which is non-configurable in the proxy target",
            ));
        }
        if !self.is_extensible_object(target)? {
            return Err(self.proxy_fail(
                "deleteProperty",
                "trap returned truish for a property of the non-extensible proxy target",
            ));
        }
        Ok(true)
    }

    /// `[[OwnPropertyKeys]] ( )`, §10.5.11†:
    /// 4. Let trap be ? GetMethod(handler, "ownKeys").
    /// 5. If trap is undefined, then a. Return ? target.[[OwnPropertyKeys]]().
    /// 6. Let trapResultArray be ? Call(trap, handler, « target »).
    /// 7. Let trapResult be ? CreateListFromArrayLike(trapResultArray,
    ///    property-key).
    /// 8. If trapResult contains any duplicate entries, throw a TypeError
    ///    exception.
    /// 9. Let extensibleTarget be ? IsExtensible(target).
    /// 10. Let targetKeys be ? target.[[OwnPropertyKeys]]().
    /// 11. (Assert: targetKeys is a List of property keys without duplicates.)
    /// 12. Let targetConfigurableKeys be a new empty List.
    /// 13. Let targetNonconfigurableKeys be a new empty List.
    /// 14. For each element key of targetKeys, do a. Let desc be ?
    ///     target.[[GetOwnProperty]](key). b. If desc is not undefined and
    ///     desc.[[Configurable]] is false, then i. Append key to
    ///     targetNonconfigurableKeys. c. Else, i. Append key to
    ///     targetConfigurableKeys.
    /// 15. If extensibleTarget is true and targetNonconfigurableKeys is empty,
    ///     then a. Return trapResult.
    /// 16. Let uncheckedResultKeys be a List whose elements are the elements
    ///     of trapResult.
    /// 17. For each element key of targetNonconfigurableKeys, do a. If
    ///     uncheckedResultKeys does not contain key, throw a TypeError
    ///     exception. b. Remove key from uncheckedResultKeys.
    /// 18. If extensibleTarget is true, return trapResult.
    /// 19. For each element key of targetConfigurableKeys, do a. If
    ///     uncheckedResultKeys does not contain key, throw a TypeError
    ///     exception. b. Remove key from uncheckedResultKeys.
    /// 20. If uncheckedResultKeys is not empty, throw a TypeError exception.
    /// 21. Return trapResult.
    pub(crate) fn proxy_own_keys(&mut self, o: Value) -> Result<Vec<Key>, Abrupt> {
        const TRAP: &str = "ownKeys";
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, TRAP)? else {
            return self.own_property_keys(target);
        };
        let trap_result_array = self.call(trap, handler, &[target])?;
        let trap_result = self.create_list_of_property_keys(trap_result_array)?;
        let mut seen = HashSet::new();
        for k in &trap_result {
            if !seen.insert(*k) {
                return Err(self.proxy_fail(TRAP, "trap returned duplicate entries"));
            }
        }
        let extensible_target = self.is_extensible_object(target)?;
        let target_keys = self.own_property_keys(target)?;
        let mut configurable = Vec::new();
        let mut nonconfigurable = Vec::new();
        for key in target_keys {
            match self.own_property_descriptor(target, key)? {
                Some(d) if d.configurable == Some(false) => nonconfigurable.push(key),
                _ => configurable.push(key),
            }
        }
        if extensible_target && nonconfigurable.is_empty() {
            return Ok(trap_result);
        }
        let mut unchecked: HashSet<Key> = trap_result.iter().copied().collect();
        for key in nonconfigurable {
            if !unchecked.remove(&key) {
                let name = self.key_text(key);
                return Err(self.proxy_fail(
                    TRAP,
                    &format!("trap result did not include the non-configurable key '{name}'"),
                ));
            }
        }
        if extensible_target {
            return Ok(trap_result);
        }
        for key in configurable {
            if !unchecked.remove(&key) {
                let name = self.key_text(key);
                return Err(self.proxy_fail(
                    TRAP,
                    &format!(
                        "trap result did not include '{name}' of the non-extensible proxy target"
                    ),
                ));
            }
        }
        if !unchecked.is_empty() {
            return Err(self.proxy_fail(
                TRAP,
                "trap returned extra keys but the proxy target is non-extensible",
            ));
        }
        Ok(trap_result)
    }

    /// CreateListFromArrayLike ( obj, property-key ), §7.3.19†:
    /// 1. If elementTypes is not present, set elementTypes to « Undefined,
    ///    Null, Boolean, String, Symbol, Number, BigInt, Object ». (Here: «
    ///    String, Symbol ».)
    /// 2. If obj is not an Object, throw a TypeError exception.
    /// 3. Let len be ? LengthOfArrayLike(obj).
    /// 4. Let list be a new empty List.
    /// 5. Let index be 0.
    /// 6. Repeat, while index < len, a. Let indexName be ! ToString(𝔽(index)).
    ///    b. Let next be ? Get(obj, indexName). c. If elementTypes does not
    ///    contain Type(next), throw a TypeError exception. d. Append next to
    ///    list. e. Set index to index + 1.
    /// 7. Return list.
    fn create_list_of_property_keys(&mut self, obj: Value) -> Result<Vec<Key>, Abrupt> {
        if !self.heap.is_object(obj) {
            return Err(self.type_error("CreateListFromArrayLike called on non-object"));
        }
        let len = self.length_of_array_like(obj)?;
        let mut list = Vec::new();
        let mut index: u64 = 0;
        while index < len {
            self.charge()?;
            let k = self.index_key(index)?;
            let next = self.get_value(obj, k)?;
            if !self.heap.is_string(next) && !self.heap.is_symbol(next) {
                return Err(self.type_error("proxy [[OwnPropertyKeys]] must return an array with only string and symbol elements"));
            }
            list.push(self.coerce_property_key(next)?);
            index = index.saturating_add(1);
        }
        Ok(list)
    }

    /// LengthOfArrayLike ( obj ), §7.3.18†: "Return ℝ(? ToLength(? Get(obj,
    /// "length")))", with ToLength (§7.1.20†): 1. Let len be ?
    /// ToIntegerOrInfinity(argument). 2. If len ≤ 0, return +0𝔽. 3. Return
    /// 𝔽(min(len, 2^53 - 1)).
    ///
    /// # Errors
    /// What the getter or ToNumber throws.
    pub fn length_of_array_like(&mut self, obj: Value) -> Result<u64, Abrupt> {
        let k = self.atoms.k_length;
        let v = self.get_value(obj, k)?;
        let n = self.to_number(v)?;
        if n.is_nan() || n <= 0.0 {
            return Ok(0);
        }
        let n = n.trunc().min(9_007_199_254_740_991.0);
        // In range: 0 < n ≤ 2^53 - 1, an integer.
        Ok(n as u64)
    }

    /// `[[Call]] ( thisArgument, argumentsList )`, §10.5.12†:
    /// 4. Let trap be ? GetMethod(handler, "apply").
    /// 5. If trap is undefined, then a. Return ? Call(target, thisArgument,
    ///    argumentsList).
    /// 6. Let argArray be CreateArrayFromList(argumentsList).
    /// 7. Return ? Call(trap, handler, « target, thisArgument, argArray »).
    ///
    /// # Errors
    /// A `TypeError` for a revoked proxy or one without `[[Call]]`; what the
    /// trap or the target throws.
    pub fn proxy_call(&mut self, o: Value, this: Value, args: &[Value]) -> Result<Value, Abrupt> {
        if !matches!(self.kind_of(o), Some(ObjKind::Proxy { call: true, .. })) {
            return Err(self.type_error("proxy is not a function"));
        }
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "apply")? else {
            return self.call(target, this, args);
        };
        let arg_array = self.create_array_from_list(args)?;
        self.call(trap, handler, &[target, this, arg_array])
    }

    /// `[[Construct]] ( argumentsList, newTarget )`, §10.5.13†:
    /// 4. (Assert: IsConstructor(target) is true.)
    /// 5. Let trap be ? GetMethod(handler, "construct").
    /// 6. If trap is undefined, then a. Return ? Construct(target,
    ///    argumentsList, newTarget).
    /// 7. Let argArray be CreateArrayFromList(argumentsList).
    /// 8. Let newObj be ? Call(trap, handler, « target, argArray, newTarget »).
    /// 9. If newObj is not an Object, throw a TypeError exception.
    /// 10. Return newObj.
    ///
    /// # Errors
    /// A `TypeError` for a revoked proxy or a non-object result; what the
    /// trap or the target throws.
    pub fn proxy_construct(
        &mut self,
        o: Value,
        args: &[Value],
        new_target: Value,
    ) -> Result<Value, Abrupt> {
        let (target, handler) = self.proxy_parts(o)?;
        let Some(trap) = self.proxy_trap(handler, "construct")? else {
            return self.construct_with_target(target, args, new_target);
        };
        let arg_array = self.create_array_from_list(args)?;
        let new_obj = self.call(trap, handler, &[target, arg_array, new_target])?;
        if !self.heap.is_object(new_obj) {
            return Err(self.proxy_fail("construct", "trap returned non-object"));
        }
        Ok(new_obj)
    }

    /// IsArray ( argument ), §7.2.2†:
    /// 1. If argument is not an Object, return false.
    /// 2. If argument is an Array exotic object, return true.
    /// 3. If argument is a Proxy exotic object, then a. Perform ?
    ///    ValidateNonRevokedProxy(argument). b. Let proxyTarget be
    ///    argument.[[ProxyTarget]]. c. Return ? IsArray(proxyTarget).
    /// 4. Return false.
    ///
    /// # Errors
    /// A `TypeError` for a revoked proxy.
    pub fn is_array_checked(&mut self, v: Value) -> Result<bool, Abrupt> {
        let mut cur = v;
        for _ in 0..MAX_PROTO_DEPTH {
            if self.heap.is_array_object(cur) {
                return Ok(true);
            }
            if !self.is_proxy(cur) {
                return Ok(false);
            }
            cur = self.proxy_parts(cur)?.0;
        }
        Err(Abrupt::Internal("proxy chain too long"))
    }
}
