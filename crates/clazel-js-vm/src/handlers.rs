//! The handlers of item 7.8's first slice: plain methods over the frame
//! region and the heap, which the interpreter loop ([`crate::interp`]) calls
//! for every op that can allocate, call out or throw, and which jit.md's
//! exits will call too.
//!
//! The handlers here cover: the slow paths of the arithmetic, comparison,
//! equality and truthiness ops on primitives; string concatenation with `+`
//! and Number to String through `clazel-js-number`; `typeof`; property get
//! and set on ordinary objects with inline caches; globals (the global object
//! and the global declarative record, `DeclareGlobals`); closures; and the
//! creation of the errors the VM throws. ToPrimitive and OrdinaryToPrimitive
//! (§7.1.1) call `valueOf` and `toString`, so an object converts only as
//! far as its methods exist: `clazel-js-builtins` (item 7.9) installs them,
//! and without it an object has none and the conversion is a `TypeError`.
//! The natives' own needs (a native constructor's `NewTarget`, the
//! intrinsics table, bound functions, wrapper objects) are here too.
//!
//! Each handler's contract is the clause of ECMA-262 it cites; the evidence is
//! the Test262 run in `tests/test262_run.rs`.

use crate::bytecode::{Const, ErrorKind, Flavor, FunctionKind, VarScoped};
use crate::heap::{ACCESSOR, Cell, Found, Lookup, ObjKind};
use crate::interp::{Abrupt, ArithOp, Hint, Intrinsic, Rel, Vm};
use crate::numeric::{self, Num, num};
use clazel_js_heap::shape::Attrs;
use clazel_js_heap::string::{JsString, Key};
use clazel_js_heap::value::{Decoded, Value};

/// A property made by a function declaration or a `var` of the global
/// environment: writable and enumerable, not configurable (§9.1.1.4.17†
/// CreateGlobalVarBinding with `D` false).
const GLOBAL_VAR: Attrs = Attrs(Attrs::WRITABLE | Attrs::ENUMERABLE);
/// Attributes of `length` and `name` of a function (§10.2.9†, §10.2.10†).
const CONFIGURABLE_ONLY: Attrs = Attrs(Attrs::CONFIGURABLE);
/// Attributes of the `name` and `message` of an error the VM throws.
const WRITABLE_CONFIGURABLE: Attrs = Attrs(Attrs::WRITABLE | Attrs::CONFIGURABLE);

impl Vm {
    // -----------------------------------------------------------------
    // Errors
    // -----------------------------------------------------------------

    /// The abrupt completion of throwing a new error of `kind`: an ordinary
    /// object with `name` and `message` (the error constructors are
    /// built-ins, 7.9).
    pub(crate) fn throw_kind(&mut self, kind: ErrorKind, msg: &str) -> Abrupt {
        let name = match kind {
            ErrorKind::TypeError => "TypeError",
            ErrorKind::ReferenceError => "ReferenceError",
            ErrorKind::SyntaxError => "SyntaxError",
            ErrorKind::RangeError => "RangeError",
        };
        match self.make_error(name, msg) {
            Ok(v) => Abrupt::Throw(v),
            Err(e) => e,
        }
    }

    /// A new error object. When the realm has the error constructors
    /// (`clazel-js-builtins` installed them), it is what `new TypeError(msg)`
    /// makes (§20.5.6.1.1† steps 2 to 4): `[[ErrorData]]`, the native error's
    /// prototype and an own non-enumerable `message`. Without them it is an
    /// ordinary object with own `name` and `message`.
    fn make_error(&mut self, name: &str, msg: &str) -> Result<Value, Abrupt> {
        let which = match name {
            "TypeError" => Intrinsic::TypeErrorPrototype,
            "RangeError" => Intrinsic::RangeErrorPrototype,
            "SyntaxError" => Intrinsic::SyntaxErrorPrototype,
            _ => Intrinsic::ReferenceErrorPrototype,
        };
        let proto = self.intrinsic(which);
        let msg_v = self.heap.new_str(msg)?;
        let (kn, km) = (self.atoms.k_name, self.atoms.k_message);
        if self.heap.is_object(proto) {
            let o = self.heap.new_object(proto, ObjKind::Error)?;
            self.heap.define(o, km, msg_v, WRITABLE_CONFIGURABLE)?;
            return Ok(o);
        }
        let proto = self.atoms.object_proto;
        let o = self.heap.new_object(proto, ObjKind::Plain)?;
        let name_v = self.heap.new_str(name)?;
        self.heap.define(o, kn, name_v, WRITABLE_CONFIGURABLE)?;
        self.heap.define(o, km, msg_v, WRITABLE_CONFIGURABLE)?;
        Ok(o)
    }

    /// A thrown `TypeError`. (Also for natives: `Err(vm.type_error(..))`.)
    pub fn type_error(&mut self, msg: &str) -> Abrupt {
        self.throw_kind(ErrorKind::TypeError, msg)
    }

    /// A thrown `ReferenceError`.
    pub fn reference_error(&mut self, msg: &str) -> Abrupt {
        self.throw_kind(ErrorKind::ReferenceError, msg)
    }

    /// A thrown `RangeError`.
    pub fn range_error(&mut self, msg: &str) -> Abrupt {
        self.throw_kind(ErrorKind::RangeError, msg)
    }

    /// A thrown `SyntaxError`.
    pub fn syntax_error(&mut self, msg: &str) -> Abrupt {
        self.throw_kind(ErrorKind::SyntaxError, msg)
    }

    // -----------------------------------------------------------------
    // Type conversions (§7.1), on primitives
    // -----------------------------------------------------------------

    /// ToBoolean, §7.1.2.
    #[must_use]
    pub fn to_boolean(&self, v: Value) -> bool {
        match v.decode() {
            Decoded::Undefined | Decoded::Null | Decoded::Hole | Decoded::Raw(_) => false,
            Decoded::Bool(b) => b,
            Decoded::Int32(i) => i != 0,
            Decoded::Double(d) => !(d == 0.0 || d.is_nan()),
            Decoded::Ref(_) => self.heap.string(v).is_none_or(|s| !s.is_empty()),
        }
    }

    /// ToPrimitive, §7.1.1†, and OrdinaryToPrimitive, §7.1.1.1†:
    /// 1. If input is an Object, then
    ///    a. Let exoticToPrim be ? GetMethod(input, @@toPrimitive).
    ///    b. If exoticToPrim is not undefined, then
    ///    i to iii. Let hint be "default", "string" or "number".
    ///    iv. Let result be ? Call(exoticToPrim, input, « hint »).
    ///    v. If result is not an Object, return result.
    ///    vi. Throw a TypeError exception.
    ///    c. If preferredType is not present, let preferredType be number.
    ///    d. Return ? OrdinaryToPrimitive(input, preferredType).
    /// 2. Return input.
    ///
    /// OrdinaryToPrimitive: the hint `string` tries `toString` then
    /// `valueOf`, any other hint the reverse; the first callable that returns
    /// a non-object wins, and none is a TypeError.
    ///
    /// # Errors
    /// The exceptions of the methods it calls, or a `TypeError`.
    pub fn to_primitive(&mut self, v: Value, hint: Hint) -> Result<Value, Abrupt> {
        if !self.heap.is_object(v) {
            return Ok(v);
        }
        let key = self.well_known_key(clazel_js_heap::symbol::TO_PRIMITIVE)?;
        let exotic = self.get_property(v, key, None)?;
        if exotic != Value::UNDEFINED && exotic != Value::NULL {
            // GetMethod, §7.3.10† step 3: not callable is a TypeError.
            if !self.heap.is_callable(exotic) {
                return Err(self.type_error("Symbol.toPrimitive is not a function"));
            }
            let h = match hint {
                Hint::Default => "default",
                Hint::Number => "number",
                Hint::String => "string",
            };
            let h = self.heap.new_str(h)?;
            let result = self.call(exotic, v, &[h])?;
            if !self.heap.is_object(result) {
                return Ok(result);
            }
            return Err(self.type_error("Cannot convert object to primitive value"));
        }
        let names = if hint == Hint::String {
            ["toString", "valueOf"]
        } else {
            ["valueOf", "toString"]
        };
        for name in names {
            // Step 2.a: Get(O, name); step 2.b: IsCallable(method).
            let method = self.get_named(v, name)?;
            if self.heap.is_callable(method) {
                let result = self.call(method, v, &[])?;
                if !self.heap.is_object(result) {
                    return Ok(result);
                }
            }
        }
        Err(self.type_error("Cannot convert object to primitive value"))
    }

    /// ToObject, §7.1.18†: `undefined` and `null` are a TypeError, a
    /// Boolean, Number or String gets its wrapper object (with the
    /// intrinsic prototype, or `%Object.prototype%` when the realm has no
    /// wrappers), an object is itself.
    ///
    /// # Errors
    /// A `TypeError` for `undefined` and `null`.
    pub fn to_object(&mut self, v: Value) -> Result<Value, Abrupt> {
        let which = match v.decode() {
            Decoded::Undefined | Decoded::Null => {
                return Err(self.type_error("Cannot convert undefined or null to object"));
            }
            Decoded::Bool(_) => Intrinsic::BooleanPrototype,
            Decoded::Int32(_) | Decoded::Double(_) => Intrinsic::NumberPrototype,
            Decoded::Ref(_) if self.heap.is_string(v) => Intrinsic::StringPrototype,
            Decoded::Ref(_) if self.heap.is_symbol(v) => Intrinsic::SymbolPrototype,
            Decoded::Ref(_) => return Ok(v),
            Decoded::Hole | Decoded::Raw(_) => {
                return Err(Abrupt::Internal("an internal value reached ToObject"));
            }
        };
        let proto = self.intrinsic(which);
        let proto = if self.heap.is_object(proto) {
            proto
        } else {
            self.atoms.object_proto
        };
        self.new_wrapper(v, proto)
    }

    /// A wrapper object for a primitive with the given prototype: for a
    /// String, with the own `length` that §10.4.3.5† StringCreate step 6
    /// defines (non-writable, non-enumerable, non-configurable).
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_wrapper(&mut self, prim: Value, proto: Value) -> Result<Value, Abrupt> {
        let o = self.heap.new_object(proto, ObjKind::Primitive(prim))?;
        if let Some(s) = self.heap.string(prim) {
            let n = i32::try_from(s.len()).map_err(|_| Abrupt::OutOfMemory)?;
            let kl = self.atoms.k_length;
            self.heap.define(o, kl, Value::int32(n), Attrs(0))?;
        }
        Ok(o)
    }

    /// ToNumber as an `f64`, §7.1.4†.
    ///
    /// # Errors
    /// The exceptions of ToPrimitive.
    pub fn to_number(&mut self, v: Value) -> Result<f64, Abrupt> {
        Ok(self.coerce_number(v)?.to_f64())
    }

    /// ToString, §7.1.17†.
    ///
    /// # Errors
    /// The exceptions of ToPrimitive.
    pub fn to_js_string(&mut self, v: Value) -> Result<JsString, Abrupt> {
        self.coerce_js_string(v)
    }

    /// ToNumber, §7.1.4†: a primitive directly, an object through
    /// ToPrimitive with the hint `number`.
    pub(crate) fn coerce_number(&mut self, v: Value) -> Result<Num, Abrupt> {
        match v.decode() {
            Decoded::Int32(i) => Ok(Num::I(i)),
            Decoded::Double(d) => Ok(Num::D(d)),
            Decoded::Undefined => Ok(Num::D(f64::NAN)),
            Decoded::Null => Ok(Num::I(0)),
            Decoded::Bool(b) => Ok(Num::I(i32::from(b))),
            Decoded::Ref(_) => match self.heap.string(v) {
                Some(s) => Ok(numeric::narrow(clazel_js_number::string_to_number(
                    &s.to_string_lossy(),
                ))),
                // §7.1.4† step 2: "If argument is either a Symbol or a
                // BigInt, throw a TypeError exception."
                None if self.heap.is_symbol(v) => {
                    Err(self.type_error("Cannot convert a Symbol value to a number"))
                }
                None => {
                    let p = self.to_primitive(v, Hint::Number)?;
                    self.coerce_number(p)
                }
            },
            Decoded::Hole | Decoded::Raw(_) => {
                Err(Abrupt::Internal("an internal value reached ToNumber"))
            }
        }
    }

    /// The Number in register `r`, converted if need be.
    pub(crate) fn number_in_reg(&mut self, r: u32) -> Result<Num, Abrupt> {
        let v = self.r(r)?;
        match num(v) {
            Some(n) => Ok(n),
            None => self.coerce_number(v),
        }
    }

    /// ToString, §7.1.17†.
    pub fn coerce_js_string(&mut self, v: Value) -> Result<JsString, Abrupt> {
        let text = match v.decode() {
            Decoded::Undefined => "undefined".to_string(),
            Decoded::Null => "null".to_string(),
            Decoded::Bool(b) => if b { "true" } else { "false" }.to_string(),
            Decoded::Int32(i) => i.to_string(),
            Decoded::Double(d) => clazel_js_number::number_to_string(d),
            Decoded::Ref(_) => {
                return match self.heap.string(v) {
                    Some(s) => Ok(s.clone()),
                    // §7.1.17† step 2: "If argument is a Symbol, throw a
                    // TypeError exception."
                    None if self.heap.is_symbol(v) => {
                        Err(self.type_error("Cannot convert a Symbol value to a string"))
                    }
                    None => {
                        let p = self.to_primitive(v, Hint::String)?;
                        self.coerce_js_string(p)
                    }
                };
            }
            Decoded::Hole | Decoded::Raw(_) => {
                return Err(Abrupt::Internal("an internal value reached ToString"));
            }
        };
        JsString::from_rust_str(&text).map_err(|_| Abrupt::OutOfMemory)
    }

    /// ToString as a value (the string itself when it is one).
    pub(crate) fn coerce_string_value(&mut self, v: Value) -> Result<Value, Abrupt> {
        if self.heap.is_string(v) {
            return Ok(v);
        }
        let s = self.coerce_js_string(v)?;
        Ok(self.heap.new_string(s)?)
    }

    /// ToPropertyKey, §7.1.19†:
    /// 1. Let key be ? ToPrimitive(argument, string).
    /// 2. If key is a Symbol, return key.
    /// 3. Return ! ToString(key).
    pub fn coerce_property_key(&mut self, v: Value) -> Result<Key, Abrupt> {
        let p = self.to_primitive(v, Hint::String)?;
        if let Some(k) = self.symbol_property_key(p) {
            return Ok(k);
        }
        let s = self.coerce_js_string(p)?;
        Ok(self.heap.intern(&s)?)
    }

    /// ToPropertyKey as a value, §7.1.19†: the Symbol itself, or the String.
    pub(crate) fn property_key_value(&mut self, v: Value) -> Result<Value, Abrupt> {
        let p = self.to_primitive(v, Hint::String)?;
        if self.heap.is_symbol(p) {
            return Ok(p);
        }
        self.coerce_string_value(p)
    }

    // -----------------------------------------------------------------
    // Operators
    // -----------------------------------------------------------------

    /// `+` off the Number path, §13.15.3 ApplyStringOrNumericBinaryOperator:
    /// a string on either side concatenates the two ToStrings.
    pub(crate) fn add_slow(&mut self, x: Value, y: Value) -> Result<Value, Abrupt> {
        if self.heap.is_object(x) || self.heap.is_object(y) {
            // Steps 1.a and 1.b of §13.15.3: ToPrimitive of the left then the
            // right operand, with the hint `default`.
            let p = self.to_primitive(x, Hint::Default)?;
            let q = self.to_primitive(y, Hint::Default)?;
            return self.add_slow(p, q);
        }
        if self.heap.is_string(x) || self.heap.is_string(y) {
            let (a, b) = (self.coerce_js_string(x)?, self.coerce_js_string(y)?);
            return match a.concat(&b) {
                Ok(s) => Ok(self.heap.new_string(s)?),
                Err(_) => Err(self.range_error("Invalid string length")),
            };
        }
        let (p, q) = (self.coerce_number(x)?, self.coerce_number(y)?);
        Ok(numeric::add(p, q))
    }

    /// The other binary arithmetic operators off the Number path: ToNumeric
    /// on both operands, then the Number operation.
    pub(crate) fn arith_slow(&mut self, op: ArithOp, x: Value, y: Value) -> Result<Value, Abrupt> {
        let p = self.coerce_number(x)?;
        let q = self.coerce_number(y)?;
        Ok(op.apply(p, q))
    }

    /// `<`, `<=`, `>`, `>=` off the Number path: IsLessThan, §7.2.12.
    pub(crate) fn relational(&mut self, op: Rel, x: Value, y: Value) -> Result<bool, Abrupt> {
        if self.heap.is_object(x) || self.heap.is_object(y) {
            // Steps 1 and 2 of IsLessThan: ToPrimitive with the hint `number`,
            // the left operand (as written in the source) first.
            let p = self.to_primitive(x, Hint::Number)?;
            let q = self.to_primitive(y, Hint::Number)?;
            return self.relational(op, p, q);
        }
        if let (Some(a), Some(b)) = (self.heap.string(x), self.heap.string(y)) {
            // Step 3: both Strings: code unit order.
            let ord = a.compare(b);
            return Ok(match op {
                Rel::Lt => ord.is_lt(),
                Rel::Le => ord.is_le(),
                Rel::Gt => ord.is_gt(),
                Rel::Ge => ord.is_ge(),
            });
        }
        let (p, q) = (self.coerce_number(x)?, self.coerce_number(y)?);
        Ok(match op {
            Rel::Lt => numeric::lt(p, q),
            Rel::Le => numeric::le(p, q),
            Rel::Gt => numeric::gt(p, q),
            Rel::Ge => numeric::ge(p, q),
        })
    }

    /// IsStrictlyEqual, §7.2.14.
    pub fn strict_equals(&self, x: Value, y: Value) -> bool {
        if let (Some(a), Some(b)) = (num(x), num(y)) {
            return numeric::equal(a, b);
        }
        if let (Some(a), Some(b)) = (self.heap.string(x), self.heap.string(y)) {
            return a == b;
        }
        x == y
    }

    /// IsLooselyEqual, §7.2.13, for primitives; an object against a
    /// primitive needs ToPrimitive.
    pub(crate) fn loose_equals(&mut self, x: Value, y: Value) -> Result<bool, Abrupt> {
        let nullish = |v: Value| v == Value::UNDEFINED || v == Value::NULL;
        let (ox, oy) = (self.heap.is_object(x), self.heap.is_object(y));
        if ox && oy {
            return Ok(x == y); // Step 1.a, SameType: IsStrictlyEqual.
        }
        if nullish(x) || nullish(y) {
            return Ok(nullish(x) && nullish(y)); // Steps 2 to 4.
        }
        let (yx, yy) = (self.heap.is_symbol(x), self.heap.is_symbol(y));
        if (yx || yy) && !(ox || oy) {
            // Step 1 (both Symbols: IsStrictlyEqual) and step 14 (a Symbol
            // against a String, Number or Boolean: false).
            return Ok(yx && yy && x == y);
        }
        if ox || oy {
            // Steps 12 and 13: an Object against a String, Number or Boolean
            // compares its ToPrimitive (hint `default`).
            let (p, q) = if ox {
                (self.to_primitive(x, Hint::Default)?, y)
            } else {
                (x, self.to_primitive(y, Hint::Default)?)
            };
            return self.loose_equals(p, q);
        }
        let (sx, sy) = (self.heap.is_string(x), self.heap.is_string(y));
        if sx && sy {
            return Ok(self.strict_equals(x, y));
        }
        // Steps 6 to 12 on primitives: Booleans, Strings and Numbers all
        // meet at Numbers.
        let (p, q) = (self.coerce_number(x)?, self.coerce_number(y)?);
        Ok(numeric::equal(p, q))
    }

    /// `typeof`, §13.5.3.1.
    pub(crate) fn type_of(&self, v: Value) -> Value {
        match v.decode() {
            Decoded::Undefined | Decoded::Hole | Decoded::Raw(_) => self.atoms.undefined,
            Decoded::Null => self.atoms.object,
            Decoded::Bool(_) => self.atoms.boolean,
            Decoded::Int32(_) | Decoded::Double(_) => self.atoms.number,
            Decoded::Ref(_) => {
                if self.heap.is_string(v) {
                    self.atoms.string
                } else if self.heap.is_symbol(v) {
                    self.atoms.symbol
                } else if self.heap.is_callable(v) {
                    self.atoms.function
                } else {
                    self.atoms.object
                }
            }
        }
    }

    // -----------------------------------------------------------------
    // Properties
    // -----------------------------------------------------------------

    /// An inline-cache hit for a get: the value, or `None` for a miss.
    pub(crate) fn ic_get(&self, base: Value, ic: u32) -> Option<Value> {
        let e = *self
            .codes
            .get(self.cur)?
            .ics
            .get(usize::try_from(ic).ok()?)?;
        if e.shape == 0 {
            return None;
        }
        let o = self.heap.obj(base)?;
        if o.shape.0 != e.shape {
            return None;
        }
        o.slots.get(usize::try_from(e.slot).ok()?).copied()
    }

    /// An inline-cache hit for a set: stores and returns true, or false for
    /// a miss.
    pub(crate) fn ic_set(&mut self, base: Value, ic: u32, v: Value) -> bool {
        let Some(e) = usize::try_from(ic)
            .ok()
            .and_then(|i| self.codes.get(self.cur)?.ics.get(i).copied())
        else {
            return false;
        };
        if e.shape == 0 {
            return false;
        }
        let Some(o) = self.heap.obj_mut(base) else {
            return false;
        };
        // An array's `length` is not an ordinary data property (§10.4.2.4†).
        if o.shape.0 != e.shape || matches!(o.kind, ObjKind::Array) {
            return false;
        }
        let Some(slot) = usize::try_from(e.slot)
            .ok()
            .and_then(|i| o.slots.get_mut(i))
        else {
            return false;
        };
        *slot = v;
        true
    }

    fn ic_install(&mut self, ic: Option<u32>, shape: u32, slot: u32) {
        let Some(ic) = ic.and_then(|i| usize::try_from(i).ok()) else {
            return;
        };
        if let Some(e) = self.codes.get_mut(self.cur).and_then(|f| f.ics.get_mut(ic)) {
            e.shape = shape;
            e.slot = slot;
        }
    }

    /// The value of a property `find` found, read for `receiver`: OrdinaryGet
    /// (§10.1.8.1†) from step 4 on.
    /// 4. If IsDataDescriptor(desc) is true, return desc.[[Value]].
    /// 5. (Assert: IsAccessorDescriptor(desc) is true.)
    /// 6. Let getter be desc.[[Get]].
    /// 7. If getter is undefined, return undefined.
    /// 8. Return ? Call(getter, Receiver).
    ///
    /// # Errors
    /// What the getter throws, or [`Abrupt::Internal`] if the heap is
    /// corrupt.
    pub(crate) fn found_value(&mut self, f: Found, receiver: Value) -> Result<Value, Abrupt> {
        let v = self
            .heap
            .slot(f.holder, f.slot)
            .ok_or(Abrupt::Internal("property slot"))?;
        if f.attrs.0 & ACCESSOR == 0 {
            return Ok(v);
        }
        let (getter, _) = self.accessor_pair(v)?;
        if getter == Value::UNDEFINED {
            return Ok(Value::UNDEFINED);
        }
        self.call(getter, receiver, &[])
    }

    /// The accessor half of OrdinarySetWithOwnDescriptor (§10.1.9.2†) for a
    /// property `find` found: `None` for a data property (the caller goes on
    /// with steps 2 and 3), else steps 4 to 7.
    /// 4. (Assert: IsAccessorDescriptor(ownDesc) is true.)
    /// 5. Let setter be ownDesc.[[Set]].
    /// 6. If setter is undefined, return false.
    /// 7. Perform ? Call(setter, Receiver, « V »). 8. Return true.
    fn set_through_accessor(
        &mut self,
        f: Found,
        receiver: Value,
        v: Value,
    ) -> Result<Option<bool>, Abrupt> {
        if f.attrs.0 & ACCESSOR == 0 {
            return Ok(None);
        }
        let pair = self
            .heap
            .slot(f.holder, f.slot)
            .ok_or(Abrupt::Internal("property slot"))?;
        let (_, setter) = self.accessor_pair(pair)?;
        if setter == Value::UNDEFINED {
            return Ok(Some(false));
        }
        self.call(setter, receiver, &[v])?;
        Ok(Some(true))
    }

    /// `[[Get]]` of `key` on a value, §6.2.5.5 GetValue step 3 and §10.1.8:
    /// an own or inherited data property of an object, `length` and the
    /// indices of a string, and a TypeError for `undefined` and `null`.
    pub(crate) fn get_property(
        &mut self,
        base: Value,
        key: Key,
        ic: Option<u32>,
    ) -> Result<Value, Abrupt> {
        match base.decode() {
            Decoded::Undefined | Decoded::Null => {
                let name = self.key_text(key);
                let what = if base == Value::NULL {
                    "null"
                } else {
                    "undefined"
                };
                Err(self.type_error(&format!(
                    "Cannot read properties of {what} (reading '{name}')"
                )))
            }
            Decoded::Ref(_) => match self.heap.cell(base) {
                Some(Cell::Object(_)) => match self.heap.find_ordinary(base, key)? {
                    Lookup::Found(f) => {
                        if f.own && f.attrs.0 & ACCESSOR == 0 && !self.heap.is_dictionary(f.shape) {
                            self.ic_install(ic, f.shape.0, f.slot);
                        }
                        self.found_value(f, base)
                    }
                    Lookup::Missing => Ok(Value::UNDEFINED),
                    // An exotic object on the chain: its own [[Get]]
                    // (`crate::exotic`), with the base as the receiver.
                    Lookup::Exotic(x) => self.internal_get(x, key, base),
                },
                Some(Cell::Str(s)) => {
                    if key == self.atoms.k_length {
                        let n = i32::try_from(s.len()).map_err(|_| Abrupt::OutOfMemory)?;
                        return Ok(Value::int32(n));
                    }
                    let unit = self
                        .heap
                        .key_string(key)
                        .and_then(array_index)
                        .and_then(|i| s.unit(i));
                    match unit {
                        Some(u) => {
                            let c = JsString::from_units(&[u]).map_err(|_| Abrupt::OutOfMemory)?;
                            Ok(self.heap.new_string(c)?)
                        }
                        None => {
                            self.get_from_primitive_proto(Intrinsic::StringPrototype, key, base)
                        }
                    }
                }
                Some(Cell::Symbol(_)) => {
                    self.get_from_primitive_proto(Intrinsic::SymbolPrototype, key, base)
                }
                _ => Err(Abrupt::Internal("property get on an internal cell")),
            },
            Decoded::Bool(_) => {
                self.get_from_primitive_proto(Intrinsic::BooleanPrototype, key, base)
            }
            Decoded::Int32(_) | Decoded::Double(_) => {
                self.get_from_primitive_proto(Intrinsic::NumberPrototype, key, base)
            }
            _ => Err(Abrupt::NotYet("property of a primitive".into())),
        }
    }

    /// `[[Get]]` on a primitive base: GetValue step 3.a makes ToObject(base)
    /// the object the property is looked up on, so the lookup is on the
    /// wrapper's prototype (the wrapper has no own properties but a String's
    /// `length` and indices, which the caller has handled). A getter found
    /// there is called with the primitive itself as its receiver (§10.1.8.1†
    /// step 8, with Receiver the base value). `NotYet` while the realm has no
    /// such prototype.
    fn get_from_primitive_proto(
        &mut self,
        which: Intrinsic,
        key: Key,
        receiver: Value,
    ) -> Result<Value, Abrupt> {
        let proto = self.intrinsic(which);
        if !self.heap.is_object(proto) {
            return Err(Abrupt::NotYet("property of a primitive".into()));
        }
        match self.heap.find(proto, key)? {
            Some(f) => self.found_value(f, receiver),
            None => Ok(Value::UNDEFINED),
        }
    }

    /// `base[key]`, GetValue §6.2.5.5† (an own or inherited data property;
    /// a primitive base is looked up on its wrapper's prototype).
    ///
    /// # Errors
    /// A `TypeError` for `undefined` and `null`, [`Abrupt::OutOfMemory`].
    pub fn get_value(&mut self, base: Value, key: Key) -> Result<Value, Abrupt> {
        self.get_property(base, key, None)
    }

    /// `base[key] = v`, PutValue §6.2.5.6† (OrdinarySet for data
    /// properties), failing as strict code does when `throw` is set.
    ///
    /// # Errors
    /// A `TypeError` when the property is read-only and `throw`, or the base
    /// is `undefined` or `null`.
    pub fn put_value(
        &mut self,
        base: Value,
        key: Key,
        v: Value,
        throw: bool,
    ) -> Result<(), Abrupt> {
        if self.heap.is_object(base)
            && let Lookup::Exotic(_) = self.heap.find_ordinary(base, key)?
        {
            return self.set_exotic(base, key, v, throw);
        }
        if self.heap.is_object(base)
            && let Some(f) = self.heap.find(base, key)?
            && f.attrs.0 & ACCESSOR != 0
        {
            if self.set_through_accessor(f, base, v)? == Some(true) {
                return Ok(());
            }
            if throw {
                let name = self.key_text(key);
                return Err(self.type_error(&format!(
                    "Cannot set property {name} which has only a getter"
                )));
            }
            return Ok(());
        }
        if self.heap.is_object(base)
            && let Some(f) = self.heap.find(base, key)?
            && f.attrs.0 & Attrs::WRITABLE == 0
        {
            if throw {
                let name = self.key_text(key);
                return Err(
                    self.type_error(&format!("Cannot assign to read only property '{name}'"))
                );
            }
            return Ok(());
        }
        self.set_property_with(base, key, v, None, throw)
    }

    /// The heap, mutably: natives define properties and allocate objects
    /// through it.
    pub fn heap_mut(&mut self) -> &mut crate::heap::Heap {
        &mut self.heap
    }

    /// `obj[idx]`: a string's character at an integer index, else
    /// ToPropertyKey and `[[Get]]`.
    pub(crate) fn get_element(&mut self, base: Value, idx: Value) -> Result<Value, Abrupt> {
        if let (Some(s), Some(n)) = (self.heap.string(base), num(idx)) {
            let d = n.to_f64();
            if d >= 0.0 && d == d.trunc() && d < 4_294_967_295.0 {
                // Integral and in range: exact.
                if let Some(u) = s.unit(d as usize) {
                    let c = JsString::from_units(&[u]).map_err(|_| Abrupt::OutOfMemory)?;
                    return Ok(self.heap.new_string(c)?);
                }
            }
        }
        if base == Value::UNDEFINED || base == Value::NULL {
            let what = if base == Value::NULL {
                "null"
            } else {
                "undefined"
            };
            return Err(self.type_error(&format!("Cannot read properties of {what}")));
        }
        let key = self.coerce_property_key(idx)?;
        self.get_property(base, key, None)
    }

    /// `[[Set]]` of `key` on a value (PutValue §6.2.5.6, OrdinarySet
    /// §10.1.9.2 for data properties): sets an own writable property, adds a
    /// property when none is found (or an inherited writable one is shadowed),
    /// and fails on a read-only one: a TypeError in strict code, nothing in
    /// sloppy code.
    pub(crate) fn set_property(
        &mut self,
        base: Value,
        key: Key,
        v: Value,
        ic: Option<u32>,
    ) -> Result<(), Abrupt> {
        let strict = self.strict();
        self.set_property_with(base, key, v, ic, strict)
    }

    /// [`Vm::set_property`] failing as `Set ( O, P, V, Throw )` (§7.3.4†)
    /// does for `throw`: a TypeError when it is true, whatever the strictness
    /// of the running function.
    pub(crate) fn set_property_with(
        &mut self,
        base: Value,
        key: Key,
        v: Value,
        ic: Option<u32>,
        strict: bool,
    ) -> Result<(), Abrupt> {
        if base == Value::UNDEFINED || base == Value::NULL {
            let name = self.key_text(key);
            return Err(self.type_error(&format!(
                "Cannot set properties of {} (setting '{name}')",
                if base == Value::NULL {
                    "null"
                } else {
                    "undefined"
                }
            )));
        }
        if !self.heap.is_object(base) {
            // PutValue (§6.2.5.6†) step 5.a: "If IsPropertyReference(V) is
            // true, then a. If HasPrimitiveBase(V) is true, i. Set base to !
            // ToObject(base). b. Let succeeded be ? base.[[Set]](V.[[ReferencedName]],
            // W, GetThisValue(V))", the receiver being the primitive: a
            // setter or a Proxy on the wrapper's chain sees it, and
            // OrdinarySet step 2.b ("If Receiver is not an Object, return
            // false") refuses the rest.
            let wrapper = self.to_object(base)?;
            let ok = self.internal_set(wrapper, key, v, base)?;
            if !ok && strict {
                let name = self.key_text(key);
                return Err(
                    self.type_error(&format!("Cannot create property '{name}' on a primitive"))
                );
            }
            return Ok(());
        }
        if let Lookup::Exotic(_) = self.heap.find_ordinary(base, key)? {
            return self.set_exotic(base, key, v, strict);
        }
        let array_key = self.heap.is_array_object(base)
            && (key == self.atoms.k_length || self.heap.key_index(key).is_some());
        let found = self.heap.find(base, key)?;
        if let Some(f) = found
            && let Some(ok) = self.set_through_accessor(f, base, v)?
        {
            if !ok && strict {
                let name = self.key_text(key);
                return Err(self.type_error(&format!(
                    "Cannot set property {name} which has only a getter"
                )));
            }
            return Ok(());
        }
        let ok = match found {
            Some(f) if f.attrs.0 & Attrs::WRITABLE == 0 => false,
            // OrdinarySetWithOwnDescriptor (§10.1.9.2†) step 2.c.ii: an
            // existing own data property of an array is changed with
            // `[[DefineOwnProperty]]` { [[Value]]: V }, which ArraySetLength
            // (§10.4.2.4†) handles for `length`.
            Some(f) if f.own && array_key && key == self.atoms.k_length => {
                let d = crate::props::PropDesc {
                    value: Some(v),
                    ..crate::props::PropDesc::default()
                };
                self.define_own_property(base, key, &d)?
            }
            // Step 2.d: no own property, so CreateDataProperty(Receiver, P, V),
            // which for an array index may grow `length` (§10.4.2.1†).
            None if array_key => self.create_data_property(base, key, v)?,
            Some(f) if !f.own && array_key => self.create_data_property(base, key, v)?,
            Some(f) if f.own => {
                self.heap.set_slot(base, f.slot, v)?;
                if !self.heap.is_dictionary(f.shape) {
                    self.ic_install(ic, f.shape.0, f.slot);
                }
                true
            }
            // Step 2.d.vi: CreateDataProperty(Receiver, P, V), which fails on an
            // object that is not extensible.
            _ if !self.heap.is_extensible(base) => false,
            _ => {
                self.heap.define(base, key, v, Attrs::ALL)?;
                true
            }
        };
        if !ok && strict {
            let name = self.key_text(key);
            return Err(self.type_error(&format!("Cannot assign to read only property '{name}'")));
        }
        Ok(())
    }

    /// `base[key] = v` when an exotic object is on `base`'s chain: `[[Set]]`
    /// with `base` the receiver (`crate::exotic`), and PutValue's step 5.d
    /// (§6.2.5.6†): "If succeeded is false and V.[[Strict]] is true, throw a
    /// TypeError exception."
    fn set_exotic(&mut self, base: Value, key: Key, v: Value, strict: bool) -> Result<(), Abrupt> {
        let ok = self.internal_set(base, key, v, base)?;
        if !ok && strict {
            let name = self.key_text(key);
            return Err(self.type_error(&format!("Cannot assign to read only property '{name}'")));
        }
        Ok(())
    }

    /// The text of a key, for messages: a Symbol's is its descriptive
    /// string.
    pub(crate) fn key_text(&self, key: Key) -> String {
        if let Some(sym) = crate::heap::Heap::key_symbol(key)
            .and_then(|id| self.symbols.get(usize::try_from(id.0).ok()?))
            .copied()
        {
            return self.symbol_descriptive_string(sym).to_string_lossy();
        }
        self.heap
            .key_string(key)
            .map(JsString::to_string_lossy)
            .unwrap_or_default()
    }

    // -----------------------------------------------------------------
    // Closures
    // -----------------------------------------------------------------

    /// OrdinaryFunctionCreate §10.2.3 and SetFunctionLength, SetFunctionName
    /// (§10.2.10†): a closure over `env` of function `code`, with `length` and
    /// `name`. (`prototype` comes with `[[Construct]]`, not yet.)
    pub(crate) fn new_closure(&mut self, code: usize, env: Value) -> Result<Value, Abrupt> {
        let (length, name_value, name_units, code_kind, flavor) = {
            let f = self
                .codes
                .get(code)
                .ok_or(Abrupt::Internal("closure of an unknown function"))?;
            (
                f.code.length,
                f.name_value,
                f.code.name.clone(),
                f.code.kind,
                f.code.flavor,
            )
        };
        let name_value = match name_value {
            Some(v) => v,
            None => {
                let s = JsString::from_units(&name_units).map_err(|_| Abrupt::OutOfMemory)?;
                let v = self.heap.new_string(s)?;
                if let Some(f) = self.codes.get_mut(code) {
                    f.name_value = Some(v);
                }
                v
            }
        };
        let code_u32 = u32::try_from(code).map_err(|_| Abrupt::Internal("function index"))?;
        // OrdinaryFunctionCreate §10.2.3† step 1, functionPrototype: the
        // intrinsic of the function's kind (§15.5.4†, §15.6.4†, §15.8.3†);
        // `%Function.prototype%` while the built-ins have not installed it.
        let kind_proto = match flavor {
            Flavor::Plain => Value::UNDEFINED,
            Flavor::Generator => self.intrinsic(Intrinsic::GeneratorFunctionPrototype),
            Flavor::Async => self.intrinsic(Intrinsic::AsyncFunctionPrototype),
            Flavor::AsyncGenerator => self.intrinsic(Intrinsic::AsyncGeneratorFunctionPrototype),
        };
        let proto = if self.heap.is_object(kind_proto) {
            kind_proto
        } else {
            self.atoms.function_proto
        };
        let f = self.heap.new_object(
            proto,
            ObjKind::Closure {
                code: code_u32,
                env,
            },
        )?;
        let len = i32::try_from(length).map_err(|_| Abrupt::Internal("function length"))?;
        let (kl, kn) = (self.atoms.k_length, self.atoms.k_name);
        self.heap
            .define(f, kl, Value::int32(len), CONFIGURABLE_ONLY)?;
        self.heap.define(f, kn, name_value, CONFIGURABLE_ONLY)?;
        if matches!(flavor, Flavor::Generator | Flavor::AsyncGenerator) {
            // InstantiateGeneratorFunctionObject §15.5.3† (and the expression
            // and method forms, and §15.6.3† for async generators): "Let
            // prototype be OrdinaryObjectCreate(%GeneratorFunction.prototype.
            // prototype%). Perform ! DefinePropertyOrThrow(F, "prototype",
            // PropertyDescriptor { [[Value]]: prototype, [[Writable]]: true,
            // [[Enumerable]]: false, [[Configurable]]: false })". It has no
            // `constructor`.
            let which = if flavor == Flavor::Generator {
                Intrinsic::GeneratorPrototype
            } else {
                Intrinsic::AsyncGeneratorPrototype
            };
            let gp = self.intrinsic(which);
            let gp = if self.heap.is_object(gp) {
                gp
            } else {
                self.atoms.object_proto
            };
            let p = self.heap.new_object(gp, ObjKind::Plain)?;
            let kp = self.atoms.k_prototype;
            self.heap.define(f, kp, p, Attrs(Attrs::WRITABLE))?;
        } else if flavor == Flavor::Plain && is_constructor_kind(code_kind) {
            // MakeConstructor, §10.2.5†: `prototype` is a fresh object whose
            // `constructor` is the function (writable, not enumerable, not
            // configurable on the function; writable and configurable on the
            // prototype).
            let object_proto = self.atoms.object_proto;
            let p = self.heap.new_object(object_proto, ObjKind::Plain)?;
            let (kc, kp) = (self.atoms.k_constructor, self.atoms.k_prototype);
            self.heap.define(p, kc, f, WRITABLE_CONFIGURABLE)?;
            self.heap.define(f, kp, p, Attrs(Attrs::WRITABLE))?;
        }
        Ok(f)
    }

    /// `[[Construct]]` of a function value, §10.2.2, for a base constructor
    /// (`function`): `this` is a new object whose prototype is the function's
    /// `prototype` property when that is an object, else `%Object.prototype%`
    /// (OrdinaryCreateFromConstructor, §10.1.13); the body runs in a frame of
    /// kind construct, whose return gives the object. Class constructors and
    /// native constructors are not yet.
    ///
    /// A native constructor runs at once ([`NativeFn`](crate::interp::NativeFn)
    /// with `new_target` set) and its result is `Some`; a bound function
    /// constructs its target (§10.4.1.2†); a closure enters a frame and the
    /// result is `None`.
    pub(crate) fn construct(
        &mut self,
        f: Value,
        args: &[Value],
        ret: Option<usize>,
    ) -> Result<Option<Value>, Abrupt> {
        self.construct_nt(f, args, ret, f)
    }

    /// [[Construct]] ( argumentsList, newTarget ) of `f` with `new_target`
    /// (`f` itself for `new f`; `super(...)` and `Reflect.construct` pass
    /// another): [`Vm::construct`] for any NewTarget.
    pub(crate) fn construct_nt(
        &mut self,
        f: Value,
        args: &[Value],
        ret: Option<usize>,
        new_target: Value,
    ) -> Result<Option<Value>, Abrupt> {
        let mut f = f;
        let mut new_target = new_target;
        let mut all_args: Option<Vec<Value>> = None;
        // §10.4.1.2 [[Construct]] of a bound function: the target, with the
        // bound arguments first; step 5, NewTarget is the target when it was
        // the bound function.
        while let Some(ObjKind::Bound(i)) = self.heap.obj(f).map(|o| o.kind) {
            let b = self.bound_fn(i)?;
            let mut all = b.args;
            all.extend_from_slice(all_args.as_deref().unwrap_or(args));
            all_args = Some(all);
            if new_target == f {
                new_target = b.target;
            }
            f = b.target;
        }
        let args = all_args.as_deref().unwrap_or(args);
        let code = match self.heap.obj(f).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => code,
            Some(ObjKind::Native(i)) => {
                if !self.native(i)?.1 {
                    return Err(self.type_error("value is not a constructor"));
                }
                self.charge()?;
                let v = self.invoke_native(i, f, Value::UNDEFINED, args, new_target)?;
                return Ok(Some(v));
            }
            Some(ObjKind::Proxy {
                construct: true, ..
            }) => {
                self.charge()?;
                let v = self.proxy_construct(f, args, new_target)?;
                return Ok(Some(v));
            }
            _ => return Err(self.type_error("value is not a constructor")),
        };
        let (kind, flavor) = self
            .codes
            .get(usize::try_from(code).map_err(|_| Abrupt::Internal("code index"))?)
            .map(|c| (c.code.kind, c.code.flavor))
            .ok_or(Abrupt::Internal("code index"))?;
        // A generator, async function or async generator has no
        // [[Construct]] (§15.5.4†, §15.6.4†, §15.8.3†: no MakeConstructor).
        if flavor != Flavor::Plain {
            return Err(self.type_error("value is not a constructor"));
        }
        match kind {
            FunctionKind::Normal | FunctionKind::Class => {
                self.construct_closure(f, code, args, ret, new_target, false)?;
            }
            FunctionKind::Derived => {
                self.construct_closure(f, code, args, ret, new_target, true)?;
            }
            _ => return Err(self.type_error("value is not a constructor")),
        }
        Ok(None)
    }

    /// `Construct ( F, argumentsList, newTarget )`, §7.3.14†, to completion:
    /// [[Construct]] with the given NewTarget, running the constructor's body
    /// (a native's, or a closure's frame, re-entering the interpreter as
    /// [`Vm::construct_value`] does).
    ///
    /// # Errors
    /// A `TypeError` if `f` is not a constructor, or what it throws.
    pub fn construct_with_target(
        &mut self,
        f: Value,
        args: &[Value],
        new_target: Value,
    ) -> Result<Value, Abrupt> {
        let saved = (self.fp, self.pc, self.cur, self.top);
        let result = match self.construct_nt(f, args, None, new_target) {
            Ok(Some(v)) => Ok(v),
            Ok(None) => self.execute(),
            Err(e) => Err(e),
        };
        (self.fp, self.pc, self.cur, self.top) = saved;
        result
    }

    /// `new f(...args)` for a native: [[Construct]] to completion.
    ///
    /// # Errors
    /// A `TypeError` if `f` is not a constructor, or what the constructor
    /// throws.
    pub fn construct_value(&mut self, f: Value, args: &[Value]) -> Result<Value, Abrupt> {
        let saved = (self.fp, self.pc, self.cur, self.top);
        let result = match self.construct(f, args, None) {
            Ok(Some(v)) => Ok(v),
            Ok(None) => self.execute(),
            Err(e) => Err(e),
        };
        (self.fp, self.pc, self.cur, self.top) = saved;
        result
    }

    /// Whether `f` has `[[Construct]]`: a `function` closure, a native
    /// made as a constructor, or a bound function of a constructor.
    #[must_use]
    pub fn is_constructor(&self, f: Value) -> bool {
        match self.heap.obj(f).map(|o| o.kind) {
            Some(ObjKind::Closure { code, .. }) => usize::try_from(code)
                .ok()
                .and_then(|i| self.codes.get(i))
                .is_some_and(|c| {
                    c.code.flavor == Flavor::Plain
                        && matches!(
                            c.code.kind,
                            FunctionKind::Normal | FunctionKind::Class | FunctionKind::Derived
                        )
                }),
            Some(ObjKind::Native(i)) => self.native(i).is_ok_and(|n| n.1),
            Some(ObjKind::Bound(i)) => self
                .bound_fn(i)
                .is_ok_and(|b| self.is_constructor(b.target)),
            Some(ObjKind::Proxy { construct, .. }) => construct,
            _ => false,
        }
    }

    /// OrdinaryCreateFromConstructor, §10.1.13†: a new ordinary object
    /// whose prototype is the `prototype` of `new_target` if that is an
    /// object, else `fallback`'s intrinsic.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn create_from_constructor(
        &mut self,
        new_target: Value,
        fallback: Intrinsic,
        kind: ObjKind,
    ) -> Result<Value, Abrupt> {
        let kp = self.atoms.k_prototype;
        let proto = if self.heap.is_object(new_target) {
            self.get_property(new_target, kp, None)?
        } else {
            Value::UNDEFINED
        };
        let proto = if self.heap.is_object(proto) {
            proto
        } else {
            // GetPrototypeFromConstructor (§10.1.14†) step 4.a: "Let realm be ?
            // GetFunctionRealm(constructor)", which throws for a revoked
            // proxy (§7.3.24† step 4.a); there is one realm, so that check is
            // all it does here.
            self.get_function_realm(new_target)?;
            let p = self.intrinsic(fallback);
            if self.heap.is_object(p) {
                p
            } else {
                self.atoms.object_proto
            }
        };
        Ok(self.heap.new_object(proto, kind)?)
    }

    /// GetFunctionRealm ( obj ), §7.3.24†, as far as it can fail: 1. If obj
    /// has a [[Realm]] internal slot, return obj.[[Realm]]. 2. If obj is a
    /// bound function exotic object, then a. Let boundTargetFunction be
    /// obj.[[BoundTargetFunction]]. b. Return ? GetFunctionRealm(boundTargetFunction).
    /// 3. If obj is a Proxy exotic object, then a. Perform ?
    /// ValidateNonRevokedProxy(obj). b. Let proxyTarget be obj.[[ProxyTarget]].
    /// c. Return ? GetFunctionRealm(proxyTarget). 4. Return the current Realm
    /// Record. (The VM has one realm, so only the TypeError of 3.a is
    /// observable.)
    ///
    /// # Errors
    /// A `TypeError` for a revoked proxy.
    pub(crate) fn get_function_realm(&mut self, obj: Value) -> Result<(), Abrupt> {
        let mut cur = obj;
        for _ in 0..crate::heap::MAX_PROTO_DEPTH {
            match self.kind_of(cur) {
                Some(ObjKind::Bound(i)) => cur = self.bound_fn(i)?.target,
                Some(ObjKind::Proxy { .. }) => cur = self.proxy_parts(cur)?.0,
                _ => return Ok(()),
            }
        }
        Err(Abrupt::Internal("function chain too long"))
    }

    /// `NewRegExp`: the literal of constant `k` (§13.2.7.3† "Runtime
    /// Semantics: Evaluation" of RegularExpressionLiteral, steps 1 to 4: the
    /// BodyText and FlagText, then RegExpCreate(pattern, flags), §22.2.3.1†).
    /// The object is made by `%RegExp%`, which `clazel-js-builtins` installs;
    /// a VM without it has no RegExp literals (`NotYet`).
    pub(crate) fn new_regexp(&mut self, k: u32) -> Result<Value, Abrupt> {
        let ctor = self.intrinsic(Intrinsic::RegExpConstructor);
        if !self.heap.is_object(ctor) {
            return Err(Abrupt::NotYet("RegExp literals".into()));
        }
        let i = usize::try_from(k).map_err(|_| Abrupt::Internal("constant index"))?;
        let (pattern, flags) = match self.codes.get(self.cur).and_then(|f| f.code.consts.get(i)) {
            Some(Const::RegExp(site)) => (site.pattern.clone(), site.flags.clone()),
            _ => {
                return Err(Abrupt::Internal(
                    "NewRegExp of a constant that is no literal",
                ));
            }
        };
        let p = JsString::from_units(&pattern).map_err(|_| Abrupt::OutOfMemory)?;
        let f = JsString::from_units(&flags).map_err(|_| Abrupt::OutOfMemory)?;
        let (p, f) = (self.heap.new_string(p)?, self.heap.new_string(f)?);
        self.construct_value(ctor, &[p, f])
    }

    // -----------------------------------------------------------------
    // Globals
    // -----------------------------------------------------------------

    /// GetValue of an identifier reference that resolved in the global
    /// environment (§9.1.1.4.1† HasBinding, §9.1.1.4.6† GetBindingValue): the
    /// declarative record first (a hole is the temporal dead zone), then the
    /// global object. An unresolvable reference is a ReferenceError when
    /// `throw_unresolvable`, else `undefined` (`typeof`'s operand).
    pub(crate) fn get_global(
        &mut self,
        key: Key,
        throw_unresolvable: bool,
    ) -> Result<Value, Abrupt> {
        if let Some(&(v, _)) = self.global_lex.get(&key) {
            if v == Value::HOLE {
                let name = self.key_text(key);
                return Err(
                    self.reference_error(&format!("Cannot access '{name}' before initialization"))
                );
            }
            return Ok(v);
        }
        let global = self.global;
        match self.heap.find(global, key)? {
            Some(f) => self.found_value(f, global),
            None if throw_unresolvable => {
                let name = self.key_text(key);
                Err(self.reference_error(&format!("{name} is not defined")))
            }
            None => Ok(Value::UNDEFINED),
        }
    }

    /// PutValue on an identifier reference resolved in the global
    /// environment (§9.1.1.4.5† SetMutableBinding).
    pub(crate) fn set_global(&mut self, key: Key, v: Value) -> Result<(), Abrupt> {
        if let Some(&(old, is_const)) = self.global_lex.get(&key) {
            let name = self.key_text(key);
            if old == Value::HOLE {
                return Err(
                    self.reference_error(&format!("Cannot access '{name}' before initialization"))
                );
            }
            if is_const {
                return Err(self.type_error("Assignment to constant variable."));
            }
            if let Some(entry) = self.global_lex.get_mut(&key) {
                entry.0 = v;
            }
            return Ok(());
        }
        let global = self.global;
        if self.heap.find(global, key)?.is_none() && self.strict() {
            // §9.1.1.2.5† step 4 on an unresolvable reference in strict code.
            let name = self.key_text(key);
            return Err(self.reference_error(&format!("{name} is not defined")));
        }
        self.set_property(global, key, v, None)
    }

    /// GlobalDeclarationInstantiation, §16.1.7†, steps 1 to 18 (see
    /// [`crate::ops::Op::DeclareGlobals`]). The checks come before any
    /// binding is created.
    pub(crate) fn declare_globals(&mut self, k: u32) -> Result<(), Abrupt> {
        let (decls, base) = {
            let f = self
                .codes
                .get(self.cur)
                .ok_or(Abrupt::Internal("code index"))?;
            let i = usize::try_from(k).map_err(|_| Abrupt::Internal("constant index"))?;
            match f.code.consts.get(i) {
                Some(Const::GlobalDeclarations(d)) => (d.clone(), f.base),
                _ => {
                    return Err(Abrupt::Internal(
                        "DeclareGlobals without a declaration record",
                    ));
                }
            }
        };
        let global = self.global;
        let mut lexical = Vec::new();
        for (name, is_const) in &decls.lexical {
            lexical.push((self.name_key(name)?, *is_const));
        }
        let mut var_names = Vec::new();
        let mut functions = Vec::new();
        for d in &decls.var_scoped {
            match d {
                VarScoped::Var(n) => var_names.push(self.name_key(n)?),
                VarScoped::Function { name, func } => {
                    let key = self.name_key(name)?;
                    var_names.push(key);
                    functions.push((key, *func));
                }
            }
        }
        let mut annexb = Vec::new();
        for n in &decls.annexb {
            annexb.push(self.name_key(n)?);
        }
        // Steps 3 and 4: a lexical name may not clash with a var name or a
        // lexical binding (HasVarDeclaration, HasLexicalDeclaration), nor with
        // a non-configurable global property (HasRestrictedGlobalProperty).
        for (key, _) in &lexical {
            let restricted = match self.heap.find(global, *key)? {
                Some(f) => f.own && f.attrs.0 & Attrs::CONFIGURABLE == 0,
                None => false,
            };
            if self.var_names.contains(key) || self.global_lex.contains_key(key) || restricted {
                let name = self.key_text(*key);
                return Err(
                    self.syntax_error(&format!("Identifier '{name}' has already been declared"))
                );
            }
        }
        // Step 5: a var name may not clash with a lexical binding.
        for key in &var_names {
            if self.global_lex.contains_key(key) {
                let name = self.key_text(*key);
                return Err(
                    self.syntax_error(&format!("Identifier '{name}' has already been declared"))
                );
            }
        }
        // Step 8 and 10: CanDeclareGlobalFunction: an existing property must be
        // configurable, or a writable enumerable data property (the global
        // object is extensible).
        for (key, _) in &functions {
            if let Some(f) = self.heap.find(global, *key)? {
                let ok = f.own
                    && (f.attrs.0 & Attrs::CONFIGURABLE != 0
                        || f.attrs.0 & (Attrs::WRITABLE | Attrs::ENUMERABLE)
                            == (Attrs::WRITABLE | Attrs::ENUMERABLE));
                if f.own && !ok {
                    let name = self.key_text(*key);
                    return Err(
                        self.type_error(&format!("Cannot declare global function '{name}'"))
                    );
                }
            }
        }
        // Step 15: the lexical bindings, uninitialized.
        for (key, is_const) in &lexical {
            self.global_lex.insert(*key, (Value::HOLE, *is_const));
        }
        // Step 16: the function objects (the last declaration of a name wins).
        for (key, func) in &functions {
            let code = base
                .checked_add(*func)
                .ok_or(Abrupt::Internal("function index"))?;
            let code = usize::try_from(code).map_err(|_| Abrupt::Internal("function index"))?;
            let f = self.new_closure(code, Value::UNDEFINED)?;
            self.heap.define(global, *key, f, GLOBAL_VAR)?;
            self.var_names.insert(*key);
        }
        // Step 17: the variables.
        for key in &var_names {
            if self.heap.find(global, *key)?.is_none() {
                self.heap
                    .define(global, *key, Value::UNDEFINED, GLOBAL_VAR)?;
            }
            self.var_names.insert(*key);
        }
        // Step 12 (Annex B.3.2.2†): functions in blocks, when no lexical
        // binding of the name exists.
        for key in &annexb {
            if !self.global_lex.contains_key(key) && self.heap.find(global, *key)?.is_none() {
                self.heap
                    .define(global, *key, Value::UNDEFINED, GLOBAL_VAR)?;
                self.var_names.insert(*key);
            }
        }
        Ok(())
    }

    fn name_key(&mut self, units: &[u16]) -> Result<Key, Abrupt> {
        let s = JsString::from_units(units).map_err(|_| Abrupt::OutOfMemory)?;
        Ok(self.heap.intern(&s)?)
    }

    // -----------------------------------------------------------------
    // Embedding helpers (used by natives and by hosts)
    // -----------------------------------------------------------------

    /// A new string value.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_string(&mut self, s: &str) -> Result<Value, Abrupt> {
        Ok(self.heap.new_str(s)?)
    }

    /// The text of a string value, if it is one.
    #[must_use]
    pub fn string_text(&self, v: Value) -> Option<String> {
        self.heap.string(v).map(JsString::to_string_lossy)
    }

    /// A new ordinary object.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_object(&mut self) -> Result<Value, Abrupt> {
        let proto = self.atoms.object_proto;
        Ok(self.heap.new_object(proto, ObjKind::Plain)?)
    }

    /// A new native function with `length` and `name`.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_native(
        &mut self,
        name: &str,
        length: i32,
        f: crate::interp::NativeFn,
    ) -> Result<Value, Abrupt> {
        self.new_native_with(name, length, f, false)
    }

    /// A new native function that has `[[Construct]]`: `new` runs `f` with
    /// [`Vm::new_target`] set to the constructor and `this` `undefined`; the
    /// result of `f` is the result of `new`. `prototype` is not made here.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_native_constructor(
        &mut self,
        name: &str,
        length: i32,
        f: crate::interp::NativeFn,
    ) -> Result<Value, Abrupt> {
        self.new_native_with(name, length, f, true)
    }

    fn new_native_with(
        &mut self,
        name: &str,
        length: i32,
        f: crate::interp::NativeFn,
        constructor: bool,
    ) -> Result<Value, Abrupt> {
        let index = u32::try_from(self.natives.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.natives.push((f, constructor));
        let proto = self.atoms.function_proto;
        let o = self.heap.new_object(proto, ObjKind::Native(index))?;
        let name_v = self.heap.new_str(name)?;
        let (kl, kn) = (self.atoms.k_length, self.atoms.k_name);
        self.heap
            .define(o, kl, Value::int32(length), CONFIGURABLE_ONLY)?;
        self.heap.define(o, kn, name_v, CONFIGURABLE_ONLY)?;
        Ok(o)
    }

    /// BoundFunctionCreate, §10.4.1.3†, without the `length` and `name`
    /// (the caller defines them): a callable that calls `target` with
    /// `this` and `args` first. Its prototype is the target's.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`].
    pub fn new_bound_function(
        &mut self,
        target: Value,
        this: Value,
        args: Vec<Value>,
    ) -> Result<Value, Abrupt> {
        let index = u32::try_from(self.bound.len()).map_err(|_| Abrupt::OutOfMemory)?;
        self.bound
            .push(crate::interp::BoundFn { target, this, args });
        let proto = self.heap.proto_of(target).unwrap_or(Value::NULL);
        Ok(self.heap.new_object(proto, ObjKind::Bound(index))?)
    }

    /// Defines (or overwrites) a writable, enumerable, configurable data
    /// property `name` of `obj`.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`] or [`Abrupt::Internal`] if `obj` is not an
    /// object.
    pub fn define_property(&mut self, obj: Value, name: &str, v: Value) -> Result<(), Abrupt> {
        let key = self.heap.intern_str(name)?;
        Ok(self.heap.define(obj, key, v, Attrs::ALL)?)
    }

    /// Defines a property of the global object.
    ///
    /// # Errors
    /// As [`Vm::define_property`].
    pub fn define_global(&mut self, name: &str, v: Value) -> Result<(), Abrupt> {
        let g = self.global;
        self.define_property(g, name, v)
    }

    /// `obj[name]`, for an own or inherited data property: `undefined` when
    /// there is none.
    ///
    /// # Errors
    /// [`Abrupt::OutOfMemory`] or [`Abrupt::Internal`].
    pub fn get_named(&mut self, obj: Value, name: &str) -> Result<Value, Abrupt> {
        let key = self.heap.intern_str(name)?;
        self.internal_get(obj, key, obj)
    }

    /// A short description of a value, for failure reports: a string's text,
    /// a Number, or an error object's `name: message`.
    pub fn describe(&mut self, v: Value) -> String {
        match v.decode() {
            Decoded::Ref(_) => {
                if let Some(s) = self.string_text(v) {
                    return format!("{s:?}");
                }
                if self.heap.is_symbol(v) {
                    return self.symbol_descriptive_string(v).to_string_lossy();
                }
                let name = self
                    .get_named(v, "name")
                    .ok()
                    .and_then(|n| self.string_text(n));
                let message = self
                    .get_named(v, "message")
                    .ok()
                    .and_then(|m| self.string_text(m));
                match (name, message) {
                    (Some(n), Some(m)) => format!("{n}: {m}"),
                    (None, Some(m)) => m,
                    _ => "[object]".to_string(),
                }
            }
            _ => self
                .coerce_js_string(v)
                .map(|s| s.to_string_lossy())
                .unwrap_or_default(),
        }
    }
}

/// The array index a canonical numeric string names: decimal digits, no
/// leading zero (except `0`), below 2^32 - 1 (§6.1.7).
fn array_index(s: &JsString) -> Option<usize> {
    let mut n: u64 = 0;
    let mut len = 0usize;
    let mut first = 0u16;
    for u in s.units() {
        let d = u.checked_sub(u16::from(b'0')).filter(|d| *d < 10)?;
        if len == 0 {
            first = u;
        }
        n = n.checked_mul(10)?.checked_add(u64::from(d))?;
        len = len.checked_add(1)?;
    }
    if len == 0 || (len > 1 && first == u16::from(b'0')) || n >= 4_294_967_295 {
        return None;
    }
    usize::try_from(n).ok()
}

/// Whether a closure of this kind has a `prototype` (§10.2.3† step 4:
/// OrdinaryFunctionCreate then MakeConstructor for a `function`; arrows and
/// methods have none; a class's `prototype` is made by `ClassSetup`).
fn is_constructor_kind(k: FunctionKind) -> bool {
    k == FunctionKind::Normal
}
