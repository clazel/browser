//! The URI handling functions (§19.2.6†): `decodeURI`,
//! `decodeURIComponent`, `encodeURI` and `encodeURIComponent`, and the
//! abstract operations Encode, Decode and ParseHexOctet they share.
//!
//! The strings are code units (`u16`), as the standard's are; [`encode`] and
//! [`decode`] are plain functions over them, so they are tested without a
//! VM. A malformed input is a `URIError` (§20.5.5.6†).

use crate::util::{METHOD, arg, define, js_string, method, new_object_with, string};
use clazel_js_heap::string::JsString;
use clazel_js_heap::value::Value;
use clazel_js_vm::heap::ObjKind;
use clazel_js_vm::interp::{Abrupt, Intrinsic, Vm};

/// Installs the four functions on the global object (§19.2†: writable, not
/// enumerable, configurable, as every global function property is).
///
/// # Errors
/// As [`crate::install`].
pub fn install(vm: &mut Vm) -> Result<(), Abrupt> {
    let g = vm.global();
    method(vm, g, "decodeURI", 1, decode_uri)?;
    method(vm, g, "decodeURIComponent", 1, decode_uri_component)?;
    method(vm, g, "encodeURI", 1, encode_uri)?;
    method(vm, g, "encodeURIComponent", 1, encode_uri_component)?;
    Ok(())
}

/// The characters `decodeURI` keeps escaped and `encodeURI` leaves
/// unescaped (§19.2.6.1† step 2, §19.2.6.3† step 2): ";/?:@&=+$,#".
pub const RESERVED_AND_HASH: &[u16] = &[
    0x3B, 0x2F, 0x3F, 0x3A, 0x40, 0x26, 0x3D, 0x2B, 0x24, 0x2C, 0x23,
];

/// A thrown `URIError` with `msg`: what `new URIError(msg)` makes
/// (§20.5.6.1.1† steps 2 and 3).
fn uri_error(vm: &mut Vm, msg: &str) -> Abrupt {
    let make = |vm: &mut Vm| -> Result<Value, Abrupt> {
        let proto = vm.intrinsic(Intrinsic::UriErrorPrototype);
        let e = new_object_with(vm, proto, ObjKind::Error)?;
        let m = string(vm, msg)?;
        define(vm, e, "message", m, METHOD)?;
        Ok(e)
    };
    match make(vm) {
        Ok(e) => Abrupt::Throw(e),
        Err(e) => e,
    }
}

/// The code units `units` as a string value.
fn units_value(vm: &mut Vm, units: &[u16]) -> Result<Value, Abrupt> {
    match JsString::from_units(units) {
        Ok(s) => js_string(vm, s),
        Err(_) => Err(vm.range_error("Invalid string length")),
    }
}

/// ToString(`v`), as code units.
fn to_units(vm: &mut Vm, v: Value) -> Result<Vec<u16>, Abrupt> {
    Ok(vm.to_js_string(v)?.units().collect())
}

/// `decodeURI ( encodedURI )`, §19.2.6.1†:
/// 1. Let uriString be ? ToString(encodedURI).
/// 2. Let preserveEscapeSet be ";/?:@&=+$,#".
/// 3. Return ? Decode(uriString, preserveEscapeSet).
fn decode_uri(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let s = to_units(vm, arg(args, 0))?;
    let r = decode(&s, RESERVED_AND_HASH).map_err(|m| uri_error(vm, m))?;
    units_value(vm, &r)
}

/// `decodeURIComponent ( encodedURIComponent )`, §19.2.6.2†:
/// 1. Let componentString be ? ToString(encodedURIComponent).
/// 2. Let preserveEscapeSet be the empty String.
/// 3. Return ? Decode(componentString, preserveEscapeSet).
fn decode_uri_component(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let s = to_units(vm, arg(args, 0))?;
    let r = decode(&s, &[]).map_err(|m| uri_error(vm, m))?;
    units_value(vm, &r)
}

/// `encodeURI ( uri )`, §19.2.6.3†:
/// 1. Let uriString be ? ToString(uri).
/// 2. Let extraUnescaped be ";/?:@&=+$,#".
/// 3. Return ? Encode(uriString, extraUnescaped).
fn encode_uri(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let s = to_units(vm, arg(args, 0))?;
    let r = encode(&s, RESERVED_AND_HASH).map_err(|m| uri_error(vm, m))?;
    units_value(vm, &r)
}

/// `encodeURIComponent ( uriComponent )`, §19.2.6.4†:
/// 1. Let componentString be ? ToString(uriComponent).
/// 2. Let extraUnescaped be the empty String.
/// 3. Return ? Encode(componentString, extraUnescaped).
fn encode_uri_component(vm: &mut Vm, _this: Value, args: &[Value]) -> Result<Value, Abrupt> {
    let s = to_units(vm, arg(args, 0))?;
    let r = encode(&s, &[]).map_err(|m| uri_error(vm, m))?;
    units_value(vm, &r)
}

/// Whether `c` is in Encode's alwaysUnescaped (step 3): the ASCII word
/// characters (`a-z`, `A-Z`, `0-9` and `_`) and "-.!~*'()".
fn always_unescaped(c: u16) -> bool {
    u8::try_from(c).is_ok_and(|b| b.is_ascii_alphanumeric() || b"_-.!~*'()".contains(&b))
}

/// The uppercase hexadecimal digit of the low four bits of `n`.
fn hex_digit(n: u8) -> u16 {
    let d = n & 0xF;
    u16::from(if d < 10 {
        b'0'.saturating_add(d)
    } else {
        b'A'.saturating_add(d.saturating_sub(10))
    })
}

/// Encode ( string, extraUnescaped ), §19.2.6.5†. `Err` is the message of
/// the `URIError` to throw.
/// 1. Let len be the length of string.
/// 2. Let R be the empty String.
/// 3. Let alwaysUnescaped be the string-concatenation of the ASCII word
///    characters and "-.!~*'()".
/// 4. Let unescapedSet be the string-concatenation of alwaysUnescaped and
///    extraUnescaped.
/// 5. Let k be 0.
/// 6. Repeat, while k < len,
///    a. Let C be the code unit at index k within string.
///    b. If unescapedSet contains C, then
///    b.i. Set k to k + 1.
///    b.ii. Set R to the string-concatenation of R and C.
///    c. Else,
///    c.i. Let cp be CodePointAt(string, k).
///    c.ii. If cp.\[\[IsUnpairedSurrogate\]\] is true, throw a URIError
///    exception.
///    c.iii. Set k to k + cp.\[\[CodeUnitCount\]\].
///    c.iv. Let Octets be the List of octets resulting by applying the
///    UTF-8 transformation to cp.\[\[CodePoint\]\].
///    c.v. For each element octet of Octets, do
///    c.v.1. Let hex be the String representation of octet, formatted as
///    an uppercase hexadecimal number.
///    c.v.2. Set R to the string-concatenation of R, "%", and
///    StringPad(hex, 2, "0", start).
/// 7. Return R.
///
/// # Errors
/// Step 6.c.ii's `URIError`.
pub fn encode(string: &[u16], extra_unescaped: &[u16]) -> Result<Vec<u16>, &'static str> {
    // 1. to 5.
    let len = string.len();
    let mut r: Vec<u16> = Vec::with_capacity(len);
    let mut k = 0usize;
    // 6.
    while k < len {
        // a.
        let c = string.get(k).copied().unwrap_or(0);
        // b.
        if always_unescaped(c) || extra_unescaped.contains(&c) {
            k = k.saturating_add(1);
            r.push(c);
            continue;
        }
        // c.i. CodePointAt ( string, position ), §11.1.4†: a lead
        // surrogate followed by a trail one is a pair; any other
        // surrogate is unpaired.
        let next = string.get(k.saturating_add(1)).copied();
        let (cp, count) = match (c, next) {
            (0xD800..=0xDBFF, Some(lo @ 0xDC00..=0xDFFF)) => {
                let hi = u32::from(c).saturating_sub(0xD800);
                let lo = u32::from(lo).saturating_sub(0xDC00);
                (
                    0x1_0000u32.saturating_add(hi << 10).saturating_add(lo),
                    2usize,
                )
            }
            // c.ii.
            (0xD800..=0xDFFF, _) => return Err("URI malformed: an unpaired surrogate"),
            _ => (u32::from(c), 1usize),
        };
        // c.iii.
        k = k.saturating_add(count);
        // c.iv.
        let ch = char::from_u32(cp).ok_or("URI malformed: an unpaired surrogate")?;
        let mut buf = [0u8; 4];
        // c.v.
        for &octet in ch.encode_utf8(&mut buf).as_bytes() {
            r.push(u16::from(b'%'));
            r.push(hex_digit(octet >> 4));
            r.push(hex_digit(octet));
        }
    }
    // 7.
    Ok(r)
}

/// ParseHexOctet ( string, position ), §19.2.6.7†: the octet the two
/// hexadecimal digits at `position` spell, or `None` (the standard's list
/// of SyntaxErrors) if they are not both hexadecimal digits.
fn parse_hex_octet(string: &[u16], position: usize) -> Option<u8> {
    let digit = |i: usize| -> Option<u8> {
        let u = *string.get(i)?;
        let c = char::from_u32(u32::from(u))?;
        u8::try_from(c.to_digit(16)?).ok()
    };
    let hi = digit(position)?;
    let lo = digit(position.checked_add(1)?)?;
    Some((hi << 4) | lo)
}

/// Decode ( string, preserveEscapeSet ), §19.2.6.6†. `Err` is the message of
/// the `URIError` to throw.
/// 1. Let len be the length of string.
/// 2. Let R be the empty String.
/// 3. Let k be 0.
/// 4. Repeat, while k < len,
///    a. Let C be the code unit at index k within string.
///    b. Let S be C.
///    c. If C is the code unit 0x0025 (PERCENT SIGN), then
///    c.i. If k + 3 > len, throw a URIError exception.
///    c.ii. Let escape be the substring of string from k to k + 3.
///    c.iii. Let B be ParseHexOctet(string, k + 1).
///    c.iv. If B is not an integer, throw a URIError exception.
///    c.v. Set k to k + 2.
///    c.vi. Let n be the number of leading 1 bits in B.
///    c.vii. If n = 0, then
///    c.vii.1. Let asciiChar be the code unit whose numeric value is B.
///    c.vii.2. If preserveEscapeSet contains asciiChar, set S to escape.
///    Otherwise, set S to asciiChar.
///    c.viii. Else,
///    c.viii.1. If n = 1 or n > 4, throw a URIError exception.
///    c.viii.2. Let Octets be « B ».
///    c.viii.3. Let j be 1.
///    c.viii.4. Repeat, while j < n,
///    c.viii.4.a. Set k to k + 1.
///    c.viii.4.b. If k + 3 > len, throw a URIError exception.
///    c.viii.4.c. If the code unit at index k within string is not the
///    code unit 0x0025 (PERCENT SIGN), throw a URIError
///    exception.
///    c.viii.4.d. Let continuationByte be ParseHexOctet(string, k + 1).
///    c.viii.4.e. If continuationByte is not an integer, throw a URIError
///    exception.
///    c.viii.4.f. Append continuationByte to Octets.
///    c.viii.4.g. Set k to k + 2.
///    c.viii.4.h. Set j to j + 1.
///    c.viii.5. Assert: The length of Octets is n.
///    c.viii.6. If Octets does not contain a valid UTF-8 encoding of a
///    Unicode code point, throw a URIError exception.
///    c.viii.7. Let V be the code point obtained by applying the UTF-8
///    transformation to Octets, that is, from a List of octets
///    into a 21-bit value.
///    c.viii.8. Set S to UTF16EncodeCodePoint(V).
///    d. Set R to the string-concatenation of R and S.
///    e. Set k to k + 1.
/// 5. Return R.
///
/// # Errors
/// The `URIError`s of steps 4.c.i, iv, viii.1, viii.4.b, c and e, and
/// viii.6.
pub fn decode(string: &[u16], preserve_escape_set: &[u16]) -> Result<Vec<u16>, &'static str> {
    const MALFORMED: &str = "URI malformed";
    const PERCENT: u16 = 0x25;
    // 1. to 3.
    let len = string.len();
    let mut r: Vec<u16> = Vec::with_capacity(len);
    let mut k = 0usize;
    // 4.
    while k < len {
        // a.
        let c = string.get(k).copied().unwrap_or(0);
        // c.
        if c == PERCENT {
            // i.
            if k.saturating_add(3) > len {
                return Err(MALFORMED);
            }
            // ii.
            let escape = string.get(k..k.saturating_add(3)).unwrap_or(&[]);
            // iii. and iv.
            let b = parse_hex_octet(string, k.saturating_add(1)).ok_or(MALFORMED)?;
            // v.
            k = k.saturating_add(2);
            // vi.
            let n = b.leading_ones();
            if n == 0 {
                // vii.
                let ascii_char = u16::from(b);
                if preserve_escape_set.contains(&ascii_char) {
                    r.extend_from_slice(escape);
                } else {
                    r.push(ascii_char);
                }
            } else {
                // viii.1.
                if n == 1 || n > 4 {
                    return Err(MALFORMED);
                }
                // 2. and 3.
                let mut octets = vec![b];
                // 4.
                for _ in 1..n {
                    // a.
                    k = k.saturating_add(1);
                    // b. and c.
                    if k.saturating_add(3) > len || string.get(k).copied() != Some(PERCENT) {
                        return Err(MALFORMED);
                    }
                    // d. and e.
                    let continuation_byte =
                        parse_hex_octet(string, k.saturating_add(1)).ok_or(MALFORMED)?;
                    // f.
                    octets.push(continuation_byte);
                    // g.
                    k = k.saturating_add(2);
                }
                // 6. and 7. Rust's UTF-8 check is the standard's "valid
                // UTF-8 encoding": no overlong form, no surrogate, nothing
                // past U+10FFFF; `n` octets that pass are one code point.
                let v = core::str::from_utf8(&octets)
                    .ok()
                    .and_then(|s| s.chars().next())
                    .ok_or(MALFORMED)?;
                // 8. and d.
                let mut buf = [0u16; 2];
                r.extend_from_slice(v.encode_utf16(&mut buf));
            }
        } else {
            // b. and d.
            r.push(c);
        }
        // e.
        k = k.saturating_add(1);
    }
    // 5.
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::{RESERVED_AND_HASH, decode, encode};

    fn u(s: &str) -> Vec<u16> {
        s.encode_utf16().collect()
    }

    #[test]
    fn encode_escapes_all_but_the_unescaped_set() {
        assert_eq!(
            encode(&u("a b&c=d/\u{e9}\u{20ac}\u{1F600}"), &[]),
            Ok(u("a%20b%26c%3Dd%2F%C3%A9%E2%82%AC%F0%9F%98%80"))
        );
        assert_eq!(encode(&u("A-z_0.!~*'()"), &[]), Ok(u("A-z_0.!~*'()")));
        assert_eq!(
            encode(&u("http://x/?a=b#c d"), RESERVED_AND_HASH),
            Ok(u("http://x/?a=b#c%20d"))
        );
        assert_eq!(encode(&[0x7F], &[]), Ok(u("%7F")));
        assert!(encode(&[0xD800], &[]).is_err());
        assert!(encode(&[0xDC00, 0x41], &[]).is_err());
        assert!(encode(&[0x41, 0xD83D], &[]).is_err());
    }

    #[test]
    fn decode_inverts_encode_and_checks_utf8() {
        assert_eq!(
            decode(&u("a%20b%C3%A9%e2%82%ac%F0%9F%98%80"), &[]),
            Ok(u("a b\u{e9}\u{20ac}\u{1F600}"))
        );
        // `decodeURI` keeps the escapes of its reserved set as they are.
        assert_eq!(
            decode(&u("%3B%2f%41%23"), RESERVED_AND_HASH),
            Ok(u("%3B%2fA%23"))
        );
        assert_eq!(decode(&u("%3B%2f%41%23"), &[]), Ok(u(";/A#")));
        for bad in [
            "%",
            "%4",
            "%zz",
            "%80",
            "%C3",
            "%C3%41",
            "%C0%80",
            "%ED%A0%80",
            "%F4%90%80%80",
            "%F8%80%80%80%80",
            "%C3A9",
        ] {
            assert!(decode(&u(bad), &[]).is_err(), "{bad}");
        }
    }
}
