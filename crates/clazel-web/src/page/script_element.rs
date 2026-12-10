//! `HTMLScriptElement` (HTML §4.12.1†): the members a script reads and
//! writes a script element through. Its `[Reflect]` attributes (`type`,
//! `noModule`, `defer`, `integrity`, `blocking`) are the bindings'; the
//! processing model is `crate::scripting::element`'s.
//!
//! <https://html.spec.whatwg.org/multipage/scripting.html#the-script-element>
//! (section numbers carry the mark † of phase-7.md: from memory, not read at
//! a pinned commit; steps are quoted by their words).
//!
//! Modelling choices:
//! - **No Trusted Types:** the IDL's `TrustedScriptURL` and `TrustedScript`
//!   unions are their string halves (the bindings' typedef), so `src`,
//!   `text`, `textContent` and `innerText` take strings unchecked, as a page
//!   without a Trusted Types policy does.
//! - `crossOrigin`, `referrerPolicy`, `fetchPriority` and `supports` keep the
//!   generated `NotSupportedError`; `innerText` is `HTMLElement`'s, which is
//!   not implemented either.
//!
//! Tier 0, not proven.

use clazel_js::{Result, Scope};
use clazel_webidl::convert::DomString;
use clazel_webidl::generated::bindings::{HTMLScriptElementImpl, NodeImpl};
use clazel_webidl::platform::ObjectKey;

use super::node::{attribute_value, element_of, remove_attribute_named, set_attribute_value};
use super::{Page, page, points_to_units, str_points};
use crate::scripting::dom;
use crate::scripting::element::ScriptElement;

/// The element's "force async", from its processing state: an element the
/// state has not seen was made by a script ("force async" starts true for
/// an element the parser did not make).
fn force_async(scope: &mut Scope<'_>, e: usize) -> Result<bool> {
    let st = crate::scripting::state::state(scope)?;
    Ok(st.scripts.get(&e).is_none_or(|s| s.force_async))
}

impl HTMLScriptElementImpl for Page {
    /// HTML §2.6.1† reflecting a `USVString` with `[ReflectURL]`-like
    /// behaviour, as `src` is defined: "1. If the content attribute is
    /// absent, return the empty string. 2. Let urlString be the result of
    /// encoding-parsing-and-serializing a URL given the attribute's value,
    /// relative to the element's node document. 3. If urlString is not
    /// failure, then return urlString. 4. Return the content attribute's
    /// value."
    fn src<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        let e = element_of(scope, this)?;
        let arena = &page(scope)?.arena;
        let Some(value) = attribute_value(arena, e, &str_points("src")) else {
            return Ok(String::new());
        };
        let base = dom::document_base_url(arena);
        Ok(match dom::parse_url(&value, base.as_ref()) {
            Some(url) => dom::serialize(&url),
            None => value.iter().filter_map(|&c| char::from_u32(c)).collect(),
        })
    }

    /// The `src` setter: "set the content attribute's value to the given
    /// value".
    fn set_src<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        let e = element_of(scope, this)?;
        set_attribute_value(page(scope)?, e, &str_points("src"), str_points(&value));
        Ok(())
    }

    /// HTML §4.12.1† "The async getter steps are: 1. If this's force async
    /// is true, then return true. 2. If this's async content attribute is
    /// present, then return true. 3. Return false."
    fn async_<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<bool> {
        let e = element_of(scope, this)?;
        if force_async(scope, e)? {
            return Ok(true);
        }
        Ok(attribute_value(&page(scope)?.arena, e, &str_points("async")).is_some())
    }

    /// "The async setter steps are: 1. Set this's force async to false. 2.
    /// If the given value is true, then set this's async content attribute
    /// to the empty string. 3. Otherwise, remove this's async content
    /// attribute."
    fn set_async_<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: bool) -> Result<()> {
        let e = element_of(scope, this)?;
        let st = crate::scripting::state::state(scope)?;
        st.scripts
            .entry(e)
            .or_insert_with(ScriptElement::script_created)
            .force_async = false;
        let p = page(scope)?;
        let name = str_points("async");
        if value {
            set_attribute_value(p, e, &name, Vec::new());
        } else {
            remove_attribute_named(p, e, &name);
        }
        Ok(())
    }

    /// HTML §4.12.1† "The text getter steps are to return this's child text
    /// content."
    fn text<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<DomString> {
        let e = element_of(scope, this)?;
        Ok(points_to_units(&dom::child_text_content(
            &page(scope)?.arena,
            e,
        )))
    }

    /// "The text setter steps are to string replace all with the given
    /// value within this" (after Trusted Types' check, which is not made:
    /// the module's modelling choices): for an element, what Node's
    /// `textContent` setter does.
    fn set_text<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: DomString) -> Result<()> {
        <Page as NodeImpl>::set_text_content(scope, this, Some(value))
    }

    /// `textContent`, which the IDL repeats on the script element for
    /// Trusted Types: Node's getter.
    fn text_content<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<Option<DomString>> {
        <Page as NodeImpl>::text_content(scope, this)
    }

    /// `textContent`'s setter: Node's (no Trusted Types check).
    fn set_text_content<'s>(
        scope: &mut Scope<'s>,
        this: ObjectKey,
        value: Option<DomString>,
    ) -> Result<()> {
        <Page as NodeImpl>::set_text_content(scope, this, value)
    }
}
