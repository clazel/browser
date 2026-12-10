//! The essential internal methods (ECMA-262 §6.1.7.2† Table 4) of every
//! object, with the exotic objects dispatched: the Proxy exotic object
//! (§10.5†, in `crate::proxy`), the String exotic object (§10.4.3†), and
//! the embedder's exotic objects, which is how WebIDL's legacy platform
//! objects (§3.9† of WebIDL: `NodeList[0]`, `HTMLCollection.name`) are
//! built.
//!
//! # The shape
//!
//! - **One method per internal method.** [`Vm::get_prototype_of`],
//!   [`Vm::set_prototype_of`], [`Vm::is_extensible_object`],
//!   [`Vm::prevent_extensions`], [`Vm::own_property_descriptor`]
//!   (`[[GetOwnProperty]]`), [`Vm::define_own_property`], [`Vm::has_property`],
//!   [`Vm::internal_get`], [`Vm::internal_set`], [`Vm::delete_property`] and
//!   [`Vm::own_property_keys`]. Each looks at the object's kind and runs the
//!   exotic definition or the ordinary one (§10.1†).
//! - **The fast paths stay.** The interpreter's property ops walk the
//!   prototype chain in the heap ([`crate::heap::Heap::find_ordinary`]),
//!   which stops at the first exotic object; from there the op goes on with
//!   that object's internal methods. A chain of ordinary objects, the common
//!   case, never leaves the heap's walk.
//! - **The embedder's objects** are [`ObjKind::Exotic`]. For four internal
//!   methods (`[[GetOwnProperty]]`, `[[DefineOwnProperty]]`, `[[Delete]]`,
//!   `[[OwnPropertyKeys]]`) the VM asks the embedder's [`ExoticHook`], which
//!   answers or says "ordinary"; the others are the ordinary ones, built on
//!   these four as §10.1† builds them (OrdinaryGet calls
//!   `[[GetOwnProperty]]`, OrdinarySet and OrdinaryHasProperty too). These
//!   are the four that WebIDL §3.9† replaces for a legacy platform object.
//! - **Modelling choice: String exotic indices.** StringGetOwnProperty
//!   (§10.4.3.5†) takes CanonicalNumericIndexString of the key and answers
//!   only for an integral index below the length; every such key is an
//!   array index here ([`crate::heap::Heap::key_index`]), because a string
//!   cannot be 2^32 - 1 code units long (`clazel-js-heap`'s limit), so the
//!   two tests agree on every key that can name a character.
//!
//! Section numbers marked † are from memory (phase-7.md's convention).

use crate::heap::{Lookup, MAX_PROTO_DEPTH, ObjKind, PROTO_CHAIN_TOO_LONG};
use crate::interp::{Abrupt, Vm};
use crate::props::PropDesc;
use clazel_js_heap::shape::Attrs;
use clazel_js_heap::string::{JsString, Key};
use clazel_js_heap::value::Value;
use std::collections::HashSet;

/// One internal method of an [`ObjKind::Exotic`] object that the embedder
/// answers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ExoticOp {
    /// `[[GetOwnProperty]] ( P )`.
    GetOwnProperty(Key),
    /// `[[DefineOwnProperty]] ( P, Desc )`.
    DefineOwnProperty(Key, PropDesc),
    /// `[[Delete]] ( P )`.
    Delete(Key),
    /// `[[OwnPropertyKeys]] ( )`: the keys the embedder adds in front of the
    /// object's ordinary ones.
    OwnPropertyKeys,
}

/// The embedder's answer to an [`ExoticOp`].
#[derive(Clone, Debug, PartialEq)]
pub enum ExoticAnswer {
    /// Run the ordinary internal method (§10.1†) on the object's own
    /// properties.
    Ordinary,
    /// The answer of `[[GetOwnProperty]]`: a complete descriptor, or none.
    Descriptor(Option<PropDesc>),
    /// The answer of `[[DefineOwnProperty]]` or `[[Delete]]`.
    Done(bool),
    /// The keys of `[[OwnPropertyKeys]]` that come before the ordinary own
    /// keys (WebIDL §3.9.6†: the supported indices, then the visible
    /// supported names).
    Keys(Vec<Key>),
}

/// The embedder's internal methods for its [`ObjKind::Exotic`] objects (see
/// [`Vm::set_exotic_hook`]).
pub type ExoticHook = fn(&mut Vm, Value, ExoticOp) -> Result<ExoticAnswer, Abrupt>;

impl Vm {
    /// Sets the embedder's internal methods for [`ObjKind::Exotic`] objects.
    /// Without one, such an object behaves as an ordinary object.
    pub fn set_exotic_hook(&mut self, hook: ExoticHook) {
        self.exotic_hook = Some(hook);
    }

    /// Makes `obj` an [`ObjKind::Exotic`] object (it must be an ordinary
    /// object the embedder made).
    ///
    /// # Errors
    /// [`Abrupt::Internal`] if `obj` is not a plain object.
    pub fn make_exotic(&mut self, obj: Value) -> Result<(), Abrupt> {
        match self.heap.obj_mut(obj) {
            Some(o) if o.kind == ObjKind::Plain => {
                o.kind = ObjKind::Exotic;
                Ok(())
            }
            _ => Err(Abrupt::Internal("make_exotic of a non-ordinary object")),
        }
    }

    pub(crate) fn kind_of(&self, o: Value) -> Option<ObjKind> {
        self.heap.obj(o).map(|x| x.kind)
    }

    /// Asks the embedder; "ordinary" without a hook.
    fn ask_embedder(&mut self, o: Value, op: ExoticOp) -> Result<ExoticAnswer, Abrupt> {
        // A module namespace object's methods are the engine's (§10.4.6).
        if let Some(answer) = self.namespace_op(o, &op)? {
            return Ok(answer);
        }
        match self.exotic_hook {
            Some(hook) => hook(self, o, op),
            None => Ok(ExoticAnswer::Ordinary),
        }
    }

    /// The string of a String exotic object (its `[[StringData]]`).
    fn string_data(&self, o: Value) -> Option<JsString> {
        match self.kind_of(o)? {
            ObjKind::Primitive(p) => self.heap.string(p).cloned(),
            _ => None,
        }
    }

    /// StringGetOwnProperty ( S, P ), §10.4.3.5†:
    /// 1. If P is not a String, return undefined.
    /// 2. Let index be CanonicalNumericIndexString(P).
    /// 3. If index is undefined, return undefined.
    /// 4. If IsIntegralNumber(index) is false, return undefined.
    /// 5. If index is -0𝔽 or index < -0𝔽, return undefined.
    /// 6. Let str be S.[[StringData]].
    /// 7. (Assert: str is a String.)
    /// 8. Let len be the length of str.
    /// 9. If ℝ(index) ≥ len, return undefined.
    /// 10. Let resultStr be the substring of str from ℝ(index) to ℝ(index) + 1.
    /// 11. Return the PropertyDescriptor { [[Value]]: resultStr, [[Writable]]:
    ///     false, [[Enumerable]]: true, [[Configurable]]: false }.
    ///
    /// Steps 2 to 5 are [`crate::heap::Heap::key_index`] (the module header's
    /// modelling choice).
    fn string_get_own_property(
        &mut self,
        s: &JsString,
        p: Key,
    ) -> Result<Option<PropDesc>, Abrupt> {
        let Some(index) = self.heap.key_index(p) else {
            return Ok(None);
        };
        let Some(unit) = usize::try_from(index).ok().and_then(|i| s.unit(i)) else {
            return Ok(None);
        };
        let c = JsString::from_units(&[unit]).map_err(|_| Abrupt::OutOfMemory)?;
        let v = self.heap.new_string(c)?;
        Ok(Some(PropDesc::data(v, Attrs(Attrs::ENUMERABLE))))
    }

    // -----------------------------------------------------------------
    // [[GetPrototypeOf]], [[SetPrototypeOf]], [[IsExtensible]],
    // [[PreventExtensions]]
    // -----------------------------------------------------------------

    /// `[[GetPrototypeOf]] ( )`: the Proxy's (§10.5.1†), else
    /// OrdinaryGetPrototypeOf (§10.1.1.1†): "Return O.[[Prototype]]".
    ///
    /// # Errors
    /// What a Proxy's trap throws.
    pub fn get_prototype_of(&mut self, o: Value) -> Result<Value, Abrupt> {
        if let Some(ObjKind::Proxy { .. }) = self.kind_of(o) {
            return self.proxy_get_prototype_of(o);
        }
        Ok(self.heap.proto_of(o).unwrap_or(Value::NULL))
    }

    /// `[[IsExtensible]] ( )`: the Proxy's (§10.5.3†), else
    /// OrdinaryIsExtensible (§10.1.3.1†): "Return O.[[Extensible]]".
    ///
    /// # Errors
    /// What a Proxy's trap throws.
    pub fn is_extensible_object(&mut self, o: Value) -> Result<bool, Abrupt> {
        if let Some(ObjKind::Proxy { .. }) = self.kind_of(o) {
            return self.proxy_is_extensible(o);
        }
        Ok(self.heap.is_extensible(o))
    }

    // -----------------------------------------------------------------
    // [[GetOwnProperty]]
    // -----------------------------------------------------------------

    /// `[[GetOwnProperty]] ( P )`, as a complete descriptor: the Proxy's
    /// (§10.5.5†), the embedder's, the String exotic object's (§10.4.3.1†:
    /// 1. Let desc be OrdinaryGetOwnProperty(S, P). 2. If desc is not
    ///    undefined, return desc. 3. Return StringGetOwnProperty(S, P).), else
    ///    OrdinaryGetOwnProperty (§10.1.5.1†).
    ///
    /// # Errors
    /// What a trap or the embedder throws.
    pub fn own_property_descriptor(
        &mut self,
        obj: Value,
        key: Key,
    ) -> Result<Option<PropDesc>, Abrupt> {
        match self.kind_of(obj) {
            Some(ObjKind::Proxy { .. }) => self.proxy_get_own_property(obj, key),
            Some(ObjKind::Exotic) => match self.ask_embedder(obj, ExoticOp::GetOwnProperty(key))? {
                ExoticAnswer::Descriptor(d) => Ok(d),
                _ => self.ordinary_own_property_descriptor(obj, key),
            },
            Some(ObjKind::Primitive(_)) => {
                if let Some(d) = self.ordinary_own_property_descriptor(obj, key)? {
                    return Ok(Some(d));
                }
                match self.string_data(obj) {
                    Some(s) => self.string_get_own_property(&s, key),
                    None => Ok(None),
                }
            }
            _ => self.ordinary_own_property_descriptor(obj, key),
        }
    }

    /// Whether `[[GetOwnProperty]]` finds `key` and it is enumerable, without
    /// making a lazy accessor's functions for an ordinary object.
    ///
    /// # Errors
    /// As [`Vm::own_property_descriptor`].
    pub fn is_enumerable_own_property(
        &mut self,
        obj: Value,
        key: Key,
    ) -> Result<Option<bool>, Abrupt> {
        if self.heap.is_exotic(obj) {
            return Ok(self
                .own_property_descriptor(obj, key)?
                .map(|d| d.enumerable == Some(true)));
        }
        Ok(self
            .get_own_property(obj, key)?
            .map(|(a, _)| a.0 & Attrs::ENUMERABLE != 0))
    }

    // -----------------------------------------------------------------
    // [[HasProperty]], [[Get]], [[Set]]
    // -----------------------------------------------------------------

    /// `[[HasProperty]] ( P )`: the Proxy's (§10.5.7†), else
    /// OrdinaryHasProperty (§10.1.7.1†):
    /// 1. Let hasOwn be ? O.[[GetOwnProperty]](P).
    /// 2. If hasOwn is not undefined, return true.
    /// 3. Let parent be ? O.[[GetPrototypeOf]]().
    /// 4. If parent is not null, then a. Return ? parent.[[HasProperty]](P).
    /// 5. Return false.
    ///
    /// # Errors
    /// What a trap or the embedder throws.
    pub fn has_property(&mut self, o: Value, key: Key) -> Result<bool, Abrupt> {
        let mut cur = o;
        for _ in 0..MAX_PROTO_DEPTH {
            match self.heap.find_ordinary(cur, key)? {
                Lookup::Found(_) => return Ok(true),
                Lookup::Missing => return Ok(false),
                Lookup::Exotic(x) => {
                    if let Some(ObjKind::Proxy { .. }) = self.kind_of(x) {
                        return self.proxy_has(x, key);
                    }
                    // §10.4.6.7 a module namespace's [[HasProperty]]: whether
                    // exports contains P (its value is not read).
                    if let Some(has) = self.namespace_has(x, key) {
                        return Ok(has);
                    }
                    if self.own_property_descriptor(x, key)?.is_some() {
                        return Ok(true);
                    }
                    let parent = self.get_prototype_of(x)?;
                    if !self.heap.is_object(parent) {
                        return Ok(false);
                    }
                    cur = parent;
                }
            }
        }
        // phase-7.md 7.19: a chain a page built longer than the walk's bound
        // is a `RangeError` (`Vm::report_heap_limit`), not an internal error.
        Err(Abrupt::Internal(PROTO_CHAIN_TOO_LONG))
    }

    /// Whether `o` has the own property `key` (HasOwnProperty, §7.3.12†:
    /// "Let desc be ? O.[[GetOwnProperty]](P). If desc is undefined, return
    /// false. Return true.").
    ///
    /// # Errors
    /// What a trap or the embedder throws.
    pub fn has_own_property(&mut self, o: Value, key: Key) -> Result<bool, Abrupt> {
        if self.heap.is_exotic(o) {
            return Ok(self.own_property_descriptor(o, key)?.is_some());
        }
        Ok(self.get_own_property(o, key)?.is_some())
    }

    /// `[[Get]] ( P, Receiver )`: the Proxy's (§10.5.8†), else OrdinaryGet
    /// (§10.1.8.1†):
    /// 1. Let desc be ? O.[[GetOwnProperty]](P).
    /// 2. If desc is undefined, then a. Let parent be ? O.[[GetPrototypeOf]]().
    ///    b. If parent is null, return undefined. c. Return ?
    ///    parent.[[Get]](P, Receiver).
    /// 3. If IsDataDescriptor(desc) is true, return desc.[[Value]].
    /// 4. (Assert: IsAccessorDescriptor(desc) is true.)
    /// 5. Let getter be desc.[[Get]].
    /// 6. If getter is undefined, return undefined.
    /// 7. Return ? Call(getter, Receiver).
    ///
    /// # Errors
    /// What a getter, a trap or the embedder throws.
    pub fn internal_get(&mut self, o: Value, key: Key, receiver: Value) -> Result<Value, Abrupt> {
        let mut cur = o;
        for _ in 0..MAX_PROTO_DEPTH {
            let x = match self.heap.find_ordinary(cur, key)? {
                Lookup::Found(f) => return self.found_value(f, receiver),
                Lookup::Missing => return Ok(Value::UNDEFINED),
                Lookup::Exotic(x) => x,
            };
            if let Some(ObjKind::Proxy { .. }) = self.kind_of(x) {
                return self.proxy_get(x, key, receiver);
            }
            match self.own_property_descriptor(x, key)? {
                Some(d) if d.is_accessor() => {
                    let getter = d.get.unwrap_or(Value::UNDEFINED);
                    if getter == Value::UNDEFINED {
                        return Ok(Value::UNDEFINED);
                    }
                    return self.call(getter, receiver, &[]);
                }
                Some(d) => return Ok(d.value.unwrap_or(Value::UNDEFINED)),
                None => {
                    let parent = self.get_prototype_of(x)?;
                    if !self.heap.is_object(parent) {
                        return Ok(Value::UNDEFINED);
                    }
                    cur = parent;
                }
            }
        }
        // phase-7.md 7.19: a chain a page built longer than the walk's bound
        // is a `RangeError` (`Vm::report_heap_limit`), not an internal error.
        Err(Abrupt::Internal(PROTO_CHAIN_TOO_LONG))
    }

    /// `[[Set]] ( P, V, Receiver )`: the Proxy's (§10.5.9†), else OrdinarySet
    /// (§10.1.9.1†):
    /// 1. Let ownDesc be ? O.[[GetOwnProperty]](P).
    /// 2. Return ? OrdinarySetWithOwnDescriptor(O, P, V, Receiver, ownDesc).
    ///
    /// with OrdinarySetWithOwnDescriptor's step 1 (§10.1.9.2†): "If ownDesc
    /// is undefined, then a. Let parent be ? O.[[GetPrototypeOf]](). b. If
    /// parent is not null, then i. Return ? parent.[[Set]](P, V, Receiver).
    /// c. Else, i. Set ownDesc to the PropertyDescriptor { [[Value]]:
    /// undefined, [[Writable]]: true, [[Enumerable]]: true,
    /// [[Configurable]]: true }."
    ///
    /// # Errors
    /// What a setter, a trap or the embedder throws.
    pub fn internal_set(
        &mut self,
        o: Value,
        key: Key,
        v: Value,
        receiver: Value,
    ) -> Result<bool, Abrupt> {
        let mut cur = o;
        for _ in 0..MAX_PROTO_DEPTH {
            if let Some(ObjKind::Proxy { .. }) = self.kind_of(cur) {
                return self.proxy_set(cur, key, v, receiver);
            }
            // §10.4.6.9 a module namespace's [[Set]]: "Return false."
            if self.is_namespace(cur) {
                return Ok(false);
            }
            if let Some(own) = self.own_property_descriptor(cur, key)? {
                return self.set_with_own_descriptor(key, v, receiver, own);
            }
            let parent = self.get_prototype_of(cur)?;
            if !self.heap.is_object(parent) {
                return self.set_with_own_descriptor(
                    key,
                    v,
                    receiver,
                    PropDesc::all(Value::UNDEFINED),
                );
            }
            cur = parent;
        }
        // phase-7.md 7.19: a chain a page built longer than the walk's bound
        // is a `RangeError` (`Vm::report_heap_limit`), not an internal error.
        Err(Abrupt::Internal(PROTO_CHAIN_TOO_LONG))
    }

    /// OrdinarySetWithOwnDescriptor ( O, P, V, Receiver, ownDesc ),
    /// §10.1.9.2†, from step 2 (step 1 is in [`Vm::internal_set`]):
    /// 2. If IsDataDescriptor(ownDesc) is true, then
    ///    a. If ownDesc.[[Writable]] is false, return false.
    ///    b. If Receiver is not an Object, return false.
    ///    c. Let existingDescriptor be ? Receiver.[[GetOwnProperty]](P).
    ///    d. If existingDescriptor is not undefined, then
    ///       i. If IsAccessorDescriptor(existingDescriptor) is true, return false.
    ///       ii. If existingDescriptor.[[Writable]] is false, return false.
    ///       iii. Let valueDesc be the PropertyDescriptor { [[Value]]: V }.
    ///       iv. Return ? Receiver.[[DefineOwnProperty]](P, valueDesc).
    ///    e. Else, i. (Assert: Receiver does not currently have a property
    ///       P.) ii. Return ? CreateDataProperty(Receiver, P, V).
    /// 3. (Assert: IsAccessorDescriptor(ownDesc) is true.)
    /// 4. Let setter be ownDesc.[[Set]].
    /// 5. If setter is undefined, return false.
    /// 6. Perform ? Call(setter, Receiver, « V »).
    /// 7. Return true.
    pub(crate) fn set_with_own_descriptor(
        &mut self,
        key: Key,
        v: Value,
        receiver: Value,
        own: PropDesc,
    ) -> Result<bool, Abrupt> {
        if !own.is_accessor() {
            if own.writable == Some(false) {
                return Ok(false);
            }
            if !self.heap.is_object(receiver) {
                return Ok(false);
            }
            return match self.own_property_descriptor(receiver, key)? {
                Some(existing) => {
                    if existing.is_accessor() || existing.writable == Some(false) {
                        return Ok(false);
                    }
                    let value_desc = PropDesc {
                        value: Some(v),
                        ..PropDesc::default()
                    };
                    self.define_own_property(receiver, key, &value_desc)
                }
                None => self.create_data_property(receiver, key, v),
            };
        }
        let setter = own.set.unwrap_or(Value::UNDEFINED);
        if setter == Value::UNDEFINED {
            return Ok(false);
        }
        self.call(setter, receiver, &[v])?;
        Ok(true)
    }

    // -----------------------------------------------------------------
    // [[DefineOwnProperty]] and [[Delete]] of the exotic objects
    // -----------------------------------------------------------------

    /// The exotic part of `[[DefineOwnProperty]]`: `Some` with the answer for
    /// a Proxy (§10.5.6†), an embedder's object that answers, or a String
    /// exotic object's index (§10.4.3.2†: 1. If P is a String, then a. Let
    /// stringDesc be StringGetOwnProperty(S, P). b. If stringDesc is not
    /// undefined, then i. Let extensible be S.[[Extensible]]. ii. Return
    /// IsCompatiblePropertyDescriptor(extensible, Desc, stringDesc). 2. Return
    /// ! OrdinaryDefineOwnProperty(S, P, Desc).); `None` when the ordinary
    /// definition applies.
    pub(crate) fn exotic_define_own_property(
        &mut self,
        obj: Value,
        key: Key,
        desc: &PropDesc,
    ) -> Result<Option<bool>, Abrupt> {
        match self.kind_of(obj) {
            Some(ObjKind::Proxy { .. }) => {
                Ok(Some(self.proxy_define_own_property(obj, key, desc)?))
            }
            Some(ObjKind::Exotic) => {
                match self.ask_embedder(obj, ExoticOp::DefineOwnProperty(key, *desc))? {
                    ExoticAnswer::Done(b) => Ok(Some(b)),
                    _ => Ok(None),
                }
            }
            Some(ObjKind::Primitive(_)) => {
                let Some(s) = self.string_data(obj) else {
                    return Ok(None);
                };
                match self.string_get_own_property(&s, key)? {
                    Some(string_desc) => {
                        let extensible = self.heap.is_extensible(obj);
                        Ok(Some(self.is_compatible_property_descriptor(
                            extensible,
                            desc,
                            Some(&string_desc),
                        )))
                    }
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    /// The exotic part of `[[Delete]]`: the Proxy's (§10.5.10†) or the
    /// embedder's answer, `None` for OrdinaryDelete (which, through
    /// `[[GetOwnProperty]]`, also covers a String exotic object's indices).
    pub(crate) fn exotic_delete(&mut self, obj: Value, key: Key) -> Result<Option<bool>, Abrupt> {
        match self.kind_of(obj) {
            Some(ObjKind::Proxy { .. }) => Ok(Some(self.proxy_delete(obj, key)?)),
            Some(ObjKind::Exotic) => match self.ask_embedder(obj, ExoticOp::Delete(key))? {
                ExoticAnswer::Done(b) => Ok(Some(b)),
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// IsCompatiblePropertyDescriptor ( Extensible, Desc, Current ),
    /// §10.1.6.2†: "Return ValidateAndApplyPropertyDescriptor(undefined, "",
    /// Extensible, Desc, Current)." With O undefined nothing is applied, so
    /// this is the validation of ValidateAndApplyPropertyDescriptor
    /// (§10.1.6.3†):
    /// 1. (Assert: P is a property key.)
    /// 2. If current is undefined, then a. If extensible is false, return
    ///    false. b. (O is undefined) return true.
    /// 3. (Assert: current is a fully populated Property Descriptor.)
    /// 4. If Desc does not have any fields, return true.
    /// 5. If current.[[Configurable]] is false, then
    ///    a. If Desc has a [[Configurable]] field and Desc.[[Configurable]] is
    ///    true, return false.
    ///    b. If Desc has an [[Enumerable]] field and Desc.[[Enumerable]] is not
    ///    current.[[Enumerable]], return false.
    ///    c. If IsGenericDescriptor(Desc) is false and
    ///    IsAccessorDescriptor(Desc) is not IsAccessorDescriptor(current),
    ///    return false.
    ///    d. If IsAccessorDescriptor(current) is true, then
    ///    i. If Desc has a [[Get]] field and SameValue(Desc.[[Get]],
    ///    current.[[Get]]) is false, return false.
    ///    ii. If Desc has a [[Set]] field and SameValue(Desc.[[Set]],
    ///    current.[[Set]]) is false, return false.
    ///    e. Else if current.[[Writable]] is false, then
    ///    i. If Desc has a [[Writable]] field and Desc.[[Writable]] is true,
    ///    return false.
    ///    ii. If Desc has a [[Value]] field and SameValue(Desc.[[Value]],
    ///    current.[[Value]]) is false, return false.
    /// 6. (O is undefined: nothing to apply.)
    /// 7. Return true.
    #[must_use]
    pub fn is_compatible_property_descriptor(
        &self,
        extensible: bool,
        desc: &PropDesc,
        current: Option<&PropDesc>,
    ) -> bool {
        let Some(current) = current else {
            return extensible;
        };
        if *desc == PropDesc::default() {
            return true;
        }
        if current.configurable == Some(false) {
            if desc.configurable == Some(true) {
                return false;
            }
            if desc.enumerable.is_some() && desc.enumerable != current.enumerable {
                return false;
            }
            let generic = !desc.is_accessor() && !desc.is_data();
            if !generic && desc.is_accessor() != current.is_accessor() {
                return false;
            }
            if current.is_accessor() {
                let same = |a: Option<Value>, b: Option<Value>| {
                    self.same_value(a.unwrap_or(Value::UNDEFINED), b.unwrap_or(Value::UNDEFINED))
                };
                if desc.get.is_some() && !same(desc.get, current.get) {
                    return false;
                }
                if desc.set.is_some() && !same(desc.set, current.set) {
                    return false;
                }
            } else if current.writable == Some(false) {
                if desc.writable == Some(true) {
                    return false;
                }
                if let Some(v) = desc.value
                    && !self.same_value(v, current.value.unwrap_or(Value::UNDEFINED))
                {
                    return false;
                }
            }
        }
        true
    }

    // -----------------------------------------------------------------
    // [[OwnPropertyKeys]]
    // -----------------------------------------------------------------

    /// `[[OwnPropertyKeys]] ( )`: the Proxy's (§10.5.11†), the embedder's
    /// keys before the ordinary ones, the String exotic object's
    /// (§10.4.3.3†: 1. Let keys be a new empty List. 2. Let str be
    /// O.[[StringData]]. 3. (Assert: str is a String.) 4. Let len be the
    /// length of str. 5. For each integer i such that 0 ≤ i < len, in
    /// ascending order, do a. Append ! ToString(𝔽(i)) to keys. 6. For each own
    /// property key P of O such that P is an array index and ! ToIntegerOrInfinity(P) ≥
    /// len, in ascending numeric index order, do a. Append P to keys. 7. For
    /// each own property key P of O such that P is a String and P is not an
    /// array index, in ascending chronological order of property creation,
    /// do a. Append P to keys. 8. For each own property key P of O such that P
    /// is a Symbol, in ascending chronological order of property creation, do
    /// a. Append P to keys. 9. Return keys.), else OrdinaryOwnPropertyKeys
    /// (§10.1.11.1†).
    ///
    /// # Errors
    /// What a trap or the embedder throws; [`Abrupt::OutOfMemory`].
    pub fn own_property_keys(&mut self, o: Value) -> Result<Vec<Key>, Abrupt> {
        let first: Vec<Key> = match self.kind_of(o) {
            Some(ObjKind::Proxy { .. }) => return self.proxy_own_keys(o),
            Some(ObjKind::Exotic) => match self.ask_embedder(o, ExoticOp::OwnPropertyKeys)? {
                ExoticAnswer::Keys(k) => k,
                _ => Vec::new(),
            },
            Some(ObjKind::Primitive(_)) => match self.string_data(o) {
                Some(s) => {
                    let mut keys = Vec::with_capacity(s.len());
                    for i in 0..s.len() {
                        keys.push(self.index_key(i as u64)?);
                    }
                    keys
                }
                None => Vec::new(),
            },
            _ => Vec::new(),
        };
        let ordinary = self.ordinary_own_property_keys(o);
        if first.is_empty() {
            return Ok(ordinary);
        }
        let seen: HashSet<Key> = first.iter().copied().collect();
        let mut keys = first;
        keys.extend(ordinary.into_iter().filter(|k| !seen.contains(k)));
        Ok(keys)
    }

    /// OrdinaryOwnPropertyKeys ( O ), §10.1.11.1†: the array indices in
    /// ascending order, then the other String keys in creation order, then
    /// the Symbol keys in creation order.
    #[must_use]
    pub fn ordinary_own_property_keys(&self, o: Value) -> Vec<Key> {
        let mut keys: Vec<Key> = self
            .heap
            .own_properties(o)
            .into_iter()
            .map(|(k, _, _)| k)
            .collect();
        keys.extend(
            self.heap
                .own_symbol_properties(o)
                .into_iter()
                .map(|(k, _, _)| k),
        );
        keys
    }

    // -----------------------------------------------------------------
    // Property descriptors as objects
    // -----------------------------------------------------------------

    /// FromPropertyDescriptor ( Desc ), §6.2.6.4†:
    /// 1. If Desc is undefined, return undefined.
    /// 2. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    /// 3. (Assert: obj is an extensible ordinary object with no own
    ///    properties.)
    /// 4. to 9. For each field of Desc that is present (`value`, `writable`,
    ///    `get`, `set`, `enumerable`, `configurable`, in that order), perform !
    ///    CreateDataPropertyOrThrow(obj, the field's name, its value).
    /// 10. Return obj.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn from_property_descriptor(&mut self, desc: Option<PropDesc>) -> Result<Value, Abrupt> {
        let Some(d) = desc else {
            return Ok(Value::UNDEFINED);
        };
        let obj = self.new_object()?;
        let fields = [
            ("value", d.value),
            ("writable", d.writable.map(Value::boolean)),
            ("get", d.get),
            ("set", d.set),
            ("enumerable", d.enumerable.map(Value::boolean)),
            ("configurable", d.configurable.map(Value::boolean)),
        ];
        for (name, v) in fields {
            if let Some(v) = v {
                let k = self.heap.intern_str(name)?;
                self.heap.define(obj, k, v, Attrs::ALL)?;
            }
        }
        Ok(obj)
    }

    /// ToPropertyDescriptor ( Obj ), §6.2.6.5†:
    /// 1. If Obj is not an Object, throw a TypeError exception.
    /// 2. Let desc be a new Property Descriptor that initially has no fields.
    /// 3. Let hasEnumerable be ? HasProperty(Obj, "enumerable").
    /// 4. If hasEnumerable is true, then a. Let enumerable be ToBoolean(? Get(Obj,
    ///    "enumerable")). b. Set desc.[[Enumerable]] to enumerable.
    /// 5. to 10. The same for "configurable", "value" and "writable".
    /// 11. Let hasGet be ? HasProperty(Obj, "get").
    /// 12. If hasGet is true, then a. Let getter be ? Get(Obj, "get"). b. If
    ///     IsCallable(getter) is false and getter is not undefined, throw a
    ///     TypeError exception. c. Set desc.[[Get]] to getter.
    /// 13. and 14. The same for "set".
    /// 15. If desc has a [[Get]] field or desc has a [[Set]] field, then a. If
    ///     desc has a [[Value]] field or desc has a [[Writable]] field, throw a
    ///     TypeError exception.
    /// 16. Return desc.
    ///
    /// # Errors
    /// The `TypeError`s above, and what a getter or trap throws.
    pub fn to_property_descriptor(&mut self, obj: Value) -> Result<PropDesc, Abrupt> {
        if !self.heap.is_object(obj) {
            return Err(self.type_error("Property description must be an object"));
        }
        let field = |vm: &mut Vm, name: &str| -> Result<Option<Value>, Abrupt> {
            let k = vm.heap.intern_str(name)?;
            if vm.has_property(obj, k)? {
                Ok(Some(vm.get_value(obj, k)?))
            } else {
                Ok(None)
            }
        };
        let enumerable = field(self, "enumerable")?.map(|v| self.to_boolean(v));
        let configurable = field(self, "configurable")?.map(|v| self.to_boolean(v));
        let value = field(self, "value")?;
        let writable = field(self, "writable")?.map(|v| self.to_boolean(v));
        let get = field(self, "get")?;
        if let Some(g) = get
            && g != Value::UNDEFINED
            && !self.heap.is_callable(g)
        {
            return Err(self.type_error("Getter must be a function"));
        }
        let set = field(self, "set")?;
        if let Some(s) = set
            && s != Value::UNDEFINED
            && !self.heap.is_callable(s)
        {
            return Err(self.type_error("Setter must be a function"));
        }
        if (get.is_some() || set.is_some()) && (value.is_some() || writable.is_some()) {
            return Err(self.type_error(
                "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute",
            ));
        }
        Ok(PropDesc {
            value,
            writable,
            get,
            set,
            enumerable,
            configurable,
        })
    }

    /// CompletePropertyDescriptor ( Desc ), §6.2.6.6†:
    /// 1. Let like be the Record { [[Value]]: undefined, [[Writable]]: false,
    ///    [[Get]]: undefined, [[Set]]: undefined, [[Enumerable]]: false,
    ///    [[Configurable]]: false }.
    /// 2. If IsGenericDescriptor(Desc) is true or IsDataDescriptor(Desc) is
    ///    true, then a. If Desc does not have a [[Value]] field, set
    ///    Desc.[[Value]] to like.[[Value]]. b. If Desc does not have a
    ///    [[Writable]] field, set Desc.[[Writable]] to like.[[Writable]].
    /// 3. Else, a. If Desc does not have a [[Get]] field, set Desc.[[Get]] to
    ///    like.[[Get]]. b. If Desc does not have a [[Set]] field, set
    ///    Desc.[[Set]] to like.[[Set]].
    /// 4. If Desc does not have an [[Enumerable]] field, set
    ///    Desc.[[Enumerable]] to like.[[Enumerable]].
    /// 5. If Desc does not have a [[Configurable]] field, set
    ///    Desc.[[Configurable]] to like.[[Configurable]].
    /// 6. Return unused.
    #[must_use]
    pub fn complete_property_descriptor(desc: PropDesc) -> PropDesc {
        let mut d = desc;
        if d.is_accessor() {
            d.get = Some(d.get.unwrap_or(Value::UNDEFINED));
            d.set = Some(d.set.unwrap_or(Value::UNDEFINED));
        } else {
            d.value = Some(d.value.unwrap_or(Value::UNDEFINED));
            d.writable = Some(d.writable.unwrap_or(false));
        }
        d.enumerable = Some(d.enumerable.unwrap_or(false));
        d.configurable = Some(d.configurable.unwrap_or(false));
        d
    }
}
