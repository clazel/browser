//! Legacy platform objects (WebIDL §3.9†): the internal methods of a wrapper
//! whose interface supports indexed or named properties (`NodeList[0]`,
//! `HTMLCollection.foo`, `element.dataset.foo`).
//!
//! <https://webidl.spec.whatwg.org/#es-legacy-platform-objects> (section
//! numbers carry the mark † of phase-7.md: the WebIDL text was not vendored
//! at a pinned commit, so they are from the living standard as read for this
//! item).
//!
//! The wrapper is a `clazel-js` host object whose data ([`Wrapper`]) is
//! exotic ([`HostObject::exotic`]); its hooks run the algorithms here. The
//! VM calls them for `[[GetOwnProperty]]`, `[[DefineOwnProperty]]`,
//! `[[Delete]]` and `[[OwnPropertyKeys]]`; `[[Get]]` and `[[Set]]` are the
//! ordinary ones over those, as WebIDL's `[[Set]]` (§3.9.2†) is for every
//! case it does not shortcut.
//!
//! Modelling choices:
//! - **The special operations are function pointers** ([`LegacyHooks`]) that
//!   the generated glue makes for the platform (`legacy_hooks` in
//!   `generated/bindings.rs`): a wrapper's data is not generic over the
//!   platform, the functions are.
//! - **The supported property indices are `0` to `length - 1`.** WebIDL
//!   requires such an interface to have an integer `length`, and every one
//!   the browser exposes defines its indices that way. The indexed getter
//!   hook answers `None` beyond them.
//! - **The named property visibility algorithm (§3.9.?) checks the cheap
//!   steps first**: whether the object or its prototype chain has the
//!   property, and only then whether the name is supported (step 1), which
//!   asks the platform for every supported name. The steps are a
//!   conjunction, and the property checks have no effect on an ordinary
//!   prototype chain, so the answer is the same; only the platform's work
//!   for a name the prototype has (`length`, `item`) is saved.
//! - **No `[Global]` interface is a legacy platform object here**: the
//!   `Window`'s named properties (the named properties object, §3.7.4†) are
//!   not made, and the generator gives `Window` no hooks.
//! - **No unforgeable named properties**: none of the interfaces with named
//!   properties has `[LegacyUnforgeable]` members, so §3.9.3†'s "P is not an
//!   unforgeable property name of O" always holds.

use clazel_js::{Exotic, HostObject, Key, Local, PropertyDescriptor, Result, Scope, ValueKind};

use crate::convert::DomString;
use crate::platform::{ObjectKey, Wrapper};

/// The indexed property getter: the value at `index`, or `None` if `index`
/// is not a supported property index.
pub type IndexedGetter = for<'s> fn(&mut Scope<'s>, ObjectKey, u32) -> Result<Option<Local<'s>>>;
/// The indexed property setter, given the ECMAScript value.
pub type IndexedSetter = for<'s> fn(&mut Scope<'s>, ObjectKey, u32, Local<'s>) -> Result<()>;
/// The named property getter, for a supported property name.
pub type NamedGetter = for<'s> fn(&mut Scope<'s>, ObjectKey, DomString) -> Result<Local<'s>>;
/// The named property setter, given the ECMAScript value.
pub type NamedSetter = for<'s> fn(&mut Scope<'s>, ObjectKey, DomString, Local<'s>) -> Result<()>;
/// The named property deleter.
pub type NamedDeleter = for<'s> fn(&mut Scope<'s>, ObjectKey, DomString) -> Result<()>;
/// The supported property names, in order.
pub type SupportedNames = for<'s> fn(&mut Scope<'s>, ObjectKey) -> Result<Vec<DomString>>;

/// What an interface that supports indexed or named properties has.
#[derive(Clone, Copy, Debug)]
pub struct LegacyHooks {
    /// The indexed property getter, if it supports indexed properties.
    pub indexed_getter: Option<IndexedGetter>,
    /// The indexed property setter.
    pub indexed_setter: Option<IndexedSetter>,
    /// The named properties, if it supports them.
    pub named: Option<NamedHooks>,
}

/// What an interface that supports named properties has.
#[derive(Clone, Copy, Debug)]
pub struct NamedHooks {
    /// The named property getter.
    pub getter: NamedGetter,
    /// The supported property names.
    pub supported: SupportedNames,
    /// The named property setter.
    pub setter: Option<NamedSetter>,
    /// The named property deleter.
    pub deleter: Option<NamedDeleter>,
    /// `[LegacyUnenumerableNamedProperties]`.
    pub unenumerable: bool,
    /// `[LegacyOverrideBuiltIns]`.
    pub override_builtins: bool,
}

impl HostObject for Wrapper {
    fn exotic(&self) -> bool {
        self.legacy.is_some()
    }

    fn get_own_property<'s>(
        &mut self,
        scope: &mut Scope<'s>,
        this: Local<'s>,
        key: Key<'_, 's>,
    ) -> Result<Exotic<Option<PropertyDescriptor<'s>>>> {
        let Some(hooks) = self.legacy else {
            return Ok(Exotic::Ordinary);
        };
        get_own_property(scope, hooks, self.key, this, key)
    }

    fn define_own_property<'s>(
        &mut self,
        scope: &mut Scope<'s>,
        this: Local<'s>,
        key: Key<'_, 's>,
        descriptor: PropertyDescriptor<'s>,
    ) -> Result<Exotic<bool>> {
        let Some(hooks) = self.legacy else {
            return Ok(Exotic::Ordinary);
        };
        define_own_property(scope, hooks, self.key, this, key, descriptor)
    }

    fn delete_property<'s>(
        &mut self,
        scope: &mut Scope<'s>,
        this: Local<'s>,
        key: Key<'_, 's>,
    ) -> Result<Exotic<bool>> {
        let Some(hooks) = self.legacy else {
            return Ok(Exotic::Ordinary);
        };
        delete(scope, hooks, self.key, this, key)
    }

    fn own_property_keys<'s>(
        &mut self,
        scope: &mut Scope<'s>,
        this: Local<'s>,
    ) -> Result<Exotic<Vec<Local<'s>>>> {
        let Some(hooks) = self.legacy else {
            return Ok(Exotic::Ordinary);
        };
        own_property_keys(scope, hooks, self.key, this)
    }
}

/// The property name `key` as a DOMString: `None` for a symbol (WebIDL's
/// "Type(P) is String").
fn string_key(scope: &mut Scope<'_>, key: Key<'_, '_>) -> Result<Option<DomString>> {
    match key {
        Key::Str(s) => Ok(Some(s.encode_utf16().collect())),
        Key::Index(i) => Ok(Some(i.to_string().encode_utf16().collect())),
        Key::Value(v) if scope.kind(v) == ValueKind::String => Ok(Some(scope.string_to_utf16(v)?)),
        Key::Value(_) => Ok(None),
    }
}

/// The named property visibility algorithm (WebIDL §3.9†), for a string
/// property `key` named `name`. The steps run in the order 2, 3, 4, 1 (see
/// the module's modelling choices).
fn is_visible(
    scope: &mut Scope<'_>,
    named: NamedHooks,
    object: ObjectKey,
    this: Local<'_>,
    key: Key<'_, '_>,
    name: &DomString,
) -> Result<bool> {
    // Step 2: "If O has an own property named P, then return false." The
    // object is ordinary while its hook runs, so this is its own ordinary
    // property.
    if scope.get_own_property(this, key)?.is_some() {
        return Ok(false);
    }
    // Step 3: "If O implements an interface that has the
    // [LegacyOverrideBuiltIns] extended attribute, then return true." (After
    // step 1, below.)
    if !named.override_builtins {
        // Step 4: "Let prototype be O.[[GetPrototypeOf]](). While prototype
        // is not null: if prototype is not a named properties object, and
        // prototype has an own property named P, then return false. Set
        // prototype to prototype.[[GetPrototypeOf]]()."
        let mut proto = scope.get_prototype_of(this)?;
        // A chain is no longer than the VM lets one be.
        for _ in 0..MAX_PROTOTYPES {
            if scope.kind(proto) == ValueKind::Null {
                break;
            }
            if scope.get_own_property(proto, key)?.is_some() {
                return Ok(false);
            }
            proto = scope.get_prototype_of(proto)?;
        }
    }
    // Step 1: "If P is not a supported property name of O, then return
    // false." Step 5: "Return true."
    let names = (named.supported)(scope, object)?;
    Ok(names.iter().any(|n| n == name))
}

/// The most prototypes a chain is walked through: more than any chain the
/// engine lets be made.
const MAX_PROTOTYPES: usize = 1 << 16;

/// `LegacyPlatformObjectGetOwnProperty(O, P, ignoreNamedProps)` (WebIDL
/// §3.9.?), with `ignoreNamedProps` false, as `[[GetOwnProperty]]` (§3.9.1†)
/// calls it.
fn get_own_property<'s>(
    scope: &mut Scope<'s>,
    hooks: LegacyHooks,
    object: ObjectKey,
    this: Local<'s>,
    key: Key<'_, 's>,
) -> Result<Exotic<Option<PropertyDescriptor<'s>>>> {
    let mut ignore_named_props = false;
    // Step 1: "If O supports indexed properties and P is an array index,
    // then:"
    if let (Some(getter), Key::Index(index)) = (hooks.indexed_getter, key) {
        // Steps 1.1-1.2: "If index is a supported property index, then: ...
        // Let value be the result of ... the indexed property getter".
        if let Some(value) = getter(scope, object, index)? {
            // Steps 1.2.4-1.2.8: { [[Value]]: value, [[Writable]]: whether
            // there is an indexed property setter, [[Enumerable]]: true,
            // [[Configurable]]: true }.
            return Ok(Exotic::Handled(Some(PropertyDescriptor {
                value: Some(value),
                writable: Some(hooks.indexed_setter.is_some()),
                enumerable: Some(true),
                configurable: Some(true),
                ..PropertyDescriptor::default()
            })));
        }
        // Step 1.3: "Set ignoreNamedProps to true."
        ignore_named_props = true;
    }
    // Step 2: "If O supports named properties and ignoreNamedProps is false,
    // then:"
    // Step 2.1: "If the result of running the named property visibility
    // algorithm with property name P and object O is true, then:"
    if let (Some(named), false) = (hooks.named, ignore_named_props)
        && let Some(name) = string_key(scope, key)?
        && is_visible(scope, named, object, this, key, &name)?
    {
        // Steps 2.1.1-2.1.9.
        let value = (named.getter)(scope, object, name)?;
        return Ok(Exotic::Handled(Some(PropertyDescriptor {
            value: Some(value),
            writable: Some(named.setter.is_some()),
            enumerable: Some(!named.unenumerable),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        })));
    }
    // Step 3: "Return OrdinaryGetOwnProperty(O, P)."
    Ok(Exotic::Ordinary)
}

/// `IsDataDescriptor` (ECMA-262 §6.2.6.2).
fn is_data_descriptor(d: &PropertyDescriptor<'_>) -> bool {
    d.value.is_some() || d.writable.is_some()
}

/// `[[DefineOwnProperty]]` (WebIDL §3.9.3†).
fn define_own_property<'s>(
    scope: &mut Scope<'s>,
    hooks: LegacyHooks,
    object: ObjectKey,
    this: Local<'s>,
    key: Key<'_, 's>,
    desc: PropertyDescriptor<'s>,
) -> Result<Exotic<bool>> {
    // Step 1: "If O supports indexed properties and P is an array index,
    // then:"
    if let (Some(_), Key::Index(index)) = (hooks.indexed_getter, key) {
        // Step 1.1: "If IsDataDescriptor(Desc) is false, then return false."
        if !is_data_descriptor(&desc) {
            return Ok(Exotic::Handled(false));
        }
        // Step 1.2: "If O does not implement an interface with an indexed
        // property setter, then return false."
        let Some(setter) = hooks.indexed_setter else {
            return Ok(Exotic::Handled(false));
        };
        // Steps 1.3-1.4: invoke the setter with Desc.[[Value]].
        let value = match desc.value {
            Some(v) => v,
            None => scope.undefined(),
        };
        setter(scope, object, index, value)?;
        return Ok(Exotic::Handled(true));
    }
    // Step 2: "If O supports named properties, O does not implement an
    // interface with the [Global] extended attribute, P is a String, and P
    // is not an unforgeable property name of O, then:"
    if let Some(named) = hooks.named
        && let Some(name) = string_key(scope, key)?
    {
        // Step 2.1: "Let creating be true if P is not a supported property
        // name, and false otherwise."
        let names = (named.supported)(scope, object)?;
        let creating = !names.contains(&name);
        // Step 2.2: "If O implements an interface with the
        // [LegacyOverrideBuiltIns] extended attribute or O does not have an
        // own property named P, then:"
        if named.override_builtins || scope.get_own_property(this, key)?.is_none() {
            // Step 2.2.1: "If creating is false and O does not implement an
            // interface with a named property setter, then return false."
            if !creating && named.setter.is_none() {
                return Ok(Exotic::Handled(false));
            }
            // Step 2.2.2: "If O implements an interface with a named
            // property setter, then:"
            if let Some(setter) = named.setter {
                // Step 2.2.2.1.
                if !is_data_descriptor(&desc) {
                    return Ok(Exotic::Handled(false));
                }
                // Steps 2.2.2.2-2.2.2.3.
                let value = match desc.value {
                    Some(v) => v,
                    None => scope.undefined(),
                };
                setter(scope, object, name, value)?;
                return Ok(Exotic::Handled(true));
            }
        }
    }
    // Step 3: "Return ! OrdinaryDefineOwnProperty(O, P, Desc)."
    Ok(Exotic::Ordinary)
}

/// `[[Delete]]` (WebIDL §3.9.4†).
fn delete<'s>(
    scope: &mut Scope<'s>,
    hooks: LegacyHooks,
    object: ObjectKey,
    this: Local<'s>,
    key: Key<'_, 's>,
) -> Result<Exotic<bool>> {
    // Step 1: "If O supports indexed properties and P is an array index,
    // then:" steps 1.1-1.3: false for a supported property index, true
    // otherwise.
    if let (Some(getter), Key::Index(index)) = (hooks.indexed_getter, key) {
        let supported = getter(scope, object, index)?.is_some();
        return Ok(Exotic::Handled(!supported));
    }
    // Step 2: "If O supports named properties, O does not implement an
    // interface with the [Global] extended attribute and the result of
    // calling the named property visibility algorithm with property name P
    // and object O is true, then:"
    if let Some(named) = hooks.named
        && let Some(name) = string_key(scope, key)?
        && is_visible(scope, named, object, this, key, &name)?
    {
        // Step 2.1: "If O does not implement an interface with a named
        // property deleter, then return false."
        let Some(deleter) = named.deleter else {
            return Ok(Exotic::Handled(false));
        };
        // Steps 2.2-2.4 (the deleters here return `undefined`).
        deleter(scope, object, name)?;
        return Ok(Exotic::Handled(true));
    }
    // Step 3: OrdinaryDelete.
    Ok(Exotic::Ordinary)
}

/// `[[OwnPropertyKeys]]` (WebIDL §3.9.6†), steps 2 and 3: the supported
/// property indices, then the visible supported names. The engine appends
/// the ordinary own keys (steps 4 and 5).
fn own_property_keys<'s>(
    scope: &mut Scope<'s>,
    hooks: LegacyHooks,
    object: ObjectKey,
    this: Local<'s>,
) -> Result<Exotic<Vec<Local<'s>>>> {
    let mut keys = Vec::new();
    // Step 2: "If O supports indexed properties, then for each index of O's
    // supported property indices, in ascending numerical order, append !
    // ToString(index) to keys."
    if let Some(getter) = hooks.indexed_getter {
        let mut index: u32 = 0;
        while index < u32::MAX && getter(scope, object, index)?.is_some() {
            keys.push(scope.number(f64::from(index)));
            index = index.saturating_add(1);
        }
    }
    // Step 3: "If O supports named properties, then for each P of O's
    // supported property names that is visible according to the named
    // property visibility algorithm, append P to keys."
    if let Some(named) = hooks.named {
        for name in (named.supported)(scope, object)? {
            let value = crate::convert::from_dom_string(scope, &name);
            if is_visible(scope, named, object, this, Key::Value(value), &name)? {
                keys.push(value);
            }
        }
    }
    Ok(Exotic::Handled(keys))
}
