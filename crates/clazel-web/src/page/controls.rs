//! `HTMLInputElement` (HTML §4.10.5†): the members a script reads and
//! writes the control's state through, over the state Phase 6's forms keep
//! (`clazel-forms`' `ExecControl` rows, [`super::forms`]): `value`,
//! `checked` and `type`. The `[Reflect]` attributes (`name`, `placeholder`,
//! `disabled`, `defaultValue`, `defaultChecked`, ...) are the bindings'.
//!
//! <https://html.spec.whatwg.org/multipage/input.html#the-input-element>
//! (section numbers carry the mark † of phase-7.md: from memory, not read at
//! a pinned commit; steps are quoted by their words).
//!
//! Modelling choices:
//! - **No text entry cursor or selection** (as [`super::input`]'s editing):
//!   the `value` setter's step that moves the cursor to the end has nothing
//!   to move, and `select`, `setSelectionRange` and the selection
//!   attributes keep the generated `NotSupportedError`.
//! - **The "filename" value mode** (a `file` input) has no files: its value
//!   is the empty string, and setting a non-empty one throws, as the
//!   standard says for a value other than the empty string.
//! - The other members (`valueAsNumber`, `stepUp`, validity, ...) keep the
//!   generated `NotSupportedError`.
//!
//! Tier 0, not proven.

use clazel_forms::exec::read::input_type_exec;
use clazel_forms::spec::InputType;
use clazel_js::{Result, Scope};
use clazel_webidl::convert::DomString;
use clazel_webidl::exception::DomErrorName;
use clazel_webidl::generated::bindings::HTMLInputElementImpl;
use clazel_webidl::platform::ObjectKey;

use super::forms::{control_value, ensure_rows, is_checked, set_control_value};
use super::node::{attribute_value, element_of, set_attribute_value};
use super::{Page, dom_error, page, points_to_units, str_points, units_to_points};

/// HTML §4.10.5† the `type` attribute's states, each with its keyword (the
/// first column of the table).
fn keyword(t: &InputType, raw: Option<&[u32]>) -> &'static str {
    match t {
        InputType::Hidden => "hidden",
        InputType::Text => "text",
        InputType::Search => "search",
        InputType::Tel => "tel",
        InputType::Url => "url",
        InputType::Email => "email",
        InputType::Password => "password",
        InputType::Checkbox => "checkbox",
        InputType::Radio => "radio",
        InputType::File => "file",
        InputType::Submit => "submit",
        InputType::Image => "image",
        InputType::Reset => "reset",
        InputType::Button => "button",
        // The states `clazel-forms` reads as text: the attribute names one of
        // them, so its keyword is the attribute's value, lowercased.
        InputType::Other => {
            let lower: String = raw
                .unwrap_or_default()
                .iter()
                .filter_map(|&c| char::from_u32(c))
                .map(|c| c.to_ascii_lowercase())
                .collect();
            [
                "number",
                "date",
                "month",
                "week",
                "time",
                "datetime-local",
                "range",
                "color",
            ]
            .into_iter()
            .find(|k| *k == lower)
            .unwrap_or("text")
        }
    }
}

/// HTML §4.10.5.4† "value mode" of each state.
enum Mode {
    /// "value": the element's value.
    Value,
    /// "default": the `value` content attribute.
    Default,
    /// "default/on": the `value` content attribute, or "on".
    DefaultOn,
    /// "filename".
    Filename,
}

fn mode(t: &InputType) -> Mode {
    match t {
        InputType::Hidden
        | InputType::Submit
        | InputType::Image
        | InputType::Reset
        | InputType::Button => Mode::Default,
        InputType::Checkbox | InputType::Radio => Mode::DefaultOn,
        InputType::File => Mode::Filename,
        _ => Mode::Value,
    }
}

impl HTMLInputElementImpl for Page {
    /// `checked` getter: "return the current checkedness of the element".
    fn checked<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<bool> {
        let e = element_of(scope, this)?;
        Ok(is_checked(page(scope)?, e))
    }

    /// `checked` setter: "set the checkedness of the element to the new
    /// value and set the element's dirty checkedness flag to true." (A radio
    /// button checked this way unchecks the others of its group: HTML
    /// §4.10.5.1.18†, "when any of the following events occur, if the
    /// element's checkedness is true after the event, the checkedness of all
    /// the other elements in the same radio button group must be set to
    /// false"; that rule is the forms crate's activation's and is not
    /// applied here.)
    fn set_checked<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: bool) -> Result<()> {
        let e = element_of(scope, this)?;
        let p = page(scope)?;
        ensure_rows(p);
        if let Some(row) = p.ui.controls.get_mut(e) {
            row.checked = value;
            row.dirty_checked = true;
        }
        Ok(())
    }

    /// `type` getter: "the type IDL attribute must reflect the respective
    /// content attribute, limited to only known values", whose missing and
    /// invalid value default is the Text state.
    fn type_<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<DomString> {
        let e = element_of(scope, this)?;
        let arena = &page(scope)?.arena;
        let raw = attribute_value(arena, e, &str_points("type"));
        let k = keyword(&input_type_exec(arena, e), raw.as_deref());
        Ok(points_to_units(&str_points(k)))
    }

    /// `type` setter: reflection sets the content attribute to the value.
    fn set_type_<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: DomString) -> Result<()> {
        let e = element_of(scope, this)?;
        set_attribute_value(
            page(scope)?,
            e,
            &str_points("type"),
            units_to_points(&value),
        );
        Ok(())
    }

    /// `value` getter, by the value mode: "value": "return the current value
    /// of the element"; "default": "if the element has a value content
    /// attribute, return that attribute's value; otherwise, return the empty
    /// string"; "default/on": the same, but "on" when there is none;
    /// "filename": the first file's name, here always the empty string.
    fn value<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<DomString> {
        let e = element_of(scope, this)?;
        let p = page(scope)?;
        let attr = attribute_value(&p.arena, e, &str_points("value"));
        let v = match mode(&input_type_exec(&p.arena, e)) {
            Mode::Value => control_value(p, e),
            Mode::Default => attr.unwrap_or_default(),
            Mode::DefaultOn => attr.unwrap_or_else(|| str_points("on")),
            Mode::Filename => Vec::new(),
        };
        Ok(points_to_units(&v))
    }

    /// `value` setter, by the value mode: "value": "1. Let oldValue be the
    /// element's value. 2. Set the element's value to the new value. 3. Set
    /// the element's dirty value flag to true. 4. Invoke the value
    /// sanitization algorithm, if the element's type attribute's current
    /// state defines one. 5. If the element's value (after applying the
    /// value sanitization algorithm) is different from oldValue, and the
    /// element has a text entry cursor position, move the text entry cursor
    /// position to the end of the text control" (no cursor here);
    /// "default" and "default/on": "set the value content attribute to the
    /// given value"; "filename": "On setting, if the new value is the empty
    /// string, empty the list of selected files; otherwise, throw an
    /// InvalidStateError DOMException."
    fn set_value<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: DomString) -> Result<()> {
        let e = element_of(scope, this)?;
        let value = units_to_points(&value);
        let p = page(scope)?;
        let t = input_type_exec(&p.arena, e);
        match mode(&t) {
            Mode::Value => {
                let sanitized = clazel_forms::exec::entry::sanitize_exec(&t, &value);
                set_control_value(p, e, sanitized);
            }
            Mode::Default | Mode::DefaultOn => {
                set_attribute_value(p, e, &str_points("value"), value);
            }
            Mode::Filename if value.is_empty() => {}
            Mode::Filename => {
                return Err(dom_error(
                    scope,
                    DomErrorName::InvalidStateError,
                    "a file input's value can only be set to the empty string",
                ));
            }
        }
        Ok(())
    }
}
