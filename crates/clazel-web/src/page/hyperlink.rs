//! `HTMLHyperlinkElementUtils` (HTML §4.6.?, "API for a and area
//! elements") for `a`: `href` and the URL's parts, read from and written to
//! the element's `href` content attribute.
//!
//! <https://html.spec.whatwg.org/multipage/links.html#api-for-a-and-area-elements>
//! (section numbers carry the mark † of phase-7.md: from memory, not read at
//! a pinned commit; steps are quoted by their words).
//!
//! Modelling choices:
//! - **The element's url is not kept**: "reinitialize url" runs "set the
//!   url" on every read, so the url is always the one the `href` attribute
//!   and the document base URL give now. The spec keeps it between reads
//!   and sets it again whenever either changes, which gives the same value.
//! - **"Encoding-parsing a URL"** parses with UTF-8: the document's encoding
//!   is not kept (`characterSet` is always "UTF-8", `node.rs`), so a
//!   document in another encoding would encode a query differently.
//! - **`area`** is not an interface the page makes elements of, so only `a`
//!   has these members.
//!
//! Tier 0, not proven.

use clazel_js::{Result, Scope};
use clazel_url::api::setters;
use clazel_url::url::record::{ParsedPath, ParsedUrl};
use clazel_webidl::generated::bindings::HTMLAnchorElementImpl;
use clazel_webidl::platform::ObjectKey;

use super::node::{attribute_value, element_of, set_attribute_value};
use super::{Page, page, points_to_string, str_points};
use crate::scripting::dom;

/// "Set the url": "1. Set this element's url to null. 2. If this element's
/// href content attribute is absent, then return. 3. Let url be the result
/// of encoding-parsing a URL given this element's href content attribute
/// value, relative to this element's node document. 4. If url is not
/// failure, then set this element's url to url." The `href` attribute's
/// value (`None` if absent) and the url (`None` if null).
fn url_of(scope: &mut Scope<'_>, this: ObjectKey) -> Result<(Option<Vec<u32>>, Option<ParsedUrl>)> {
    let e = element_of(scope, this)?;
    let arena = &page(scope)?.arena;
    let href = attribute_value(arena, e, &str_points("href"));
    let url = href.as_ref().and_then(|h| {
        let base = dom::document_base_url(arena);
        dom::parse_url(h, base.as_ref())
    });
    Ok((href, url))
}

/// "Update href": "set the element's href content attribute's value to the
/// element's url, serialized."
fn update_href(scope: &mut Scope<'_>, this: ObjectKey, url: &ParsedUrl) -> Result<()> {
    let e = element_of(scope, this)?;
    let value = str_points(&dom::serialize(url));
    set_attribute_value(page(scope)?, e, &str_points("href"), value);
    Ok(())
}

/// A setter of a part: "1. Reinitialize url. 2. If this's url is null [or
/// ...], then return. 3. Basic URL parse the given value ... with this's url
/// as url and [the part's] state as state override. 4. Update href." The
/// part's own conditions in step 2 (a URL that cannot have a
/// username/password/port, an opaque path) are in `clazel-url`'s setters,
/// which leave the URL unchanged when they hold.
fn set_part(
    scope: &mut Scope<'_>,
    this: ObjectKey,
    value: &str,
    set: impl FnOnce(&mut ParsedUrl, &[u32]),
) -> Result<()> {
    let (_, url) = url_of(scope, this)?;
    let Some(mut url) = url else {
        return Ok(());
    };
    set(&mut url, &str_points(value));
    update_href(scope, this, &url)
}

/// A getter of a part: the empty string when the url is null, else `get`.
fn get_part(
    scope: &mut Scope<'_>,
    this: ObjectKey,
    get: impl FnOnce(&ParsedUrl) -> String,
) -> Result<String> {
    let (_, url) = url_of(scope, this)?;
    Ok(url.as_ref().map(get).unwrap_or_default())
}

fn s(points: &[u32]) -> String {
    points_to_string(points)
}

/// URL §4.? the "host" getter's value: the host serialized, then ":" and the
/// port if there is one.
fn host_text(url: &ParsedUrl) -> String {
    let Some(h) = &url.host else {
        return String::new();
    };
    let mut out = s(&h.serialize());
    if let Some(p) = url.port {
        out.push(':');
        out.push_str(&p.to_string());
    }
    out
}

impl HTMLAnchorElementImpl for Page {
    /// `href` getter: "1. Reinitialize url. 2. Let url be this's url. 3. If
    /// url is null and this has no href content attribute, return the empty
    /// string. 4. Otherwise, if url is null, return this's href content
    /// attribute's value. 5. Return url, serialized."
    fn href<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        let (href, url) = url_of(scope, this)?;
        Ok(match (url, href) {
            (Some(u), _) => dom::serialize(&u),
            (None, Some(h)) => s(&h),
            (None, None) => String::new(),
        })
    }

    /// `href` setter: "set this's href content attribute's value to the
    /// given value."
    fn set_href<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        let e = element_of(scope, this)?;
        set_attribute_value(page(scope)?, e, &str_points("href"), str_points(&value));
        Ok(())
    }

    /// `origin` getter: "1. Reinitialize url. 2. If this's url is null,
    /// return the empty string. 3. Return the serialization of this's url's
    /// origin." An opaque origin serializes as "null".
    fn origin<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| {
            let tuple = ["http", "https", "ws", "wss", "ftp"]
                .iter()
                .any(|x| u.scheme.iter().copied().eq(x.chars().map(u32::from)));
            if tuple && u.host.is_some() {
                format!("{}://{}", s(&u.scheme), host_text(u))
            } else {
                "null".to_owned()
            }
        })
    }

    /// `protocol` getter: "2. If this's url is null, return ':'. 3. Return
    /// this's url's scheme, followed by ':'."
    fn protocol<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        let (_, url) = url_of(scope, this)?;
        Ok(match url {
            Some(u) => format!("{}:", s(&u.scheme)),
            None => ":".to_owned(),
        })
    }

    fn set_protocol<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_protocol)
    }

    /// `username` getter: "this's url's username" (empty for a null url).
    fn username<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| s(&u.username))
    }

    fn set_username<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_username)
    }

    /// `password` getter: "this's url's password" (empty for a null url).
    fn password<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| s(&u.password))
    }

    fn set_password<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_password)
    }

    /// `host` getter: "3. If url or url's host is null, return the empty
    /// string. 4. If url's port is null, return url's host, serialized. 5.
    /// Return url's host, serialized, followed by ':' and url's port,
    /// serialized."
    fn host<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, host_text)
    }

    fn set_host<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_host)
    }

    /// `hostname` getter: "3. If url or url's host is null, return the
    /// empty string. 4. Return url's host, serialized."
    fn hostname<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| {
            u.host
                .as_ref()
                .map(|h| s(&h.serialize()))
                .unwrap_or_default()
        })
    }

    fn set_hostname<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_hostname)
    }

    /// `port` getter: "3. If url or url's port is null, return the empty
    /// string. 4. Return url's port, serialized."
    fn port<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| {
            u.port.map(|p| p.to_string()).unwrap_or_default()
        })
    }

    fn set_port<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_port)
    }

    /// `pathname` getter: "3. If url is null, return the empty string. 4.
    /// Return the result of URL path serializing url."
    fn pathname<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| match &u.path {
            ParsedPath::Opaque(p) => s(p),
            ParsedPath::List(segments) => {
                let mut out = String::new();
                for seg in segments {
                    out.push('/');
                    out.push_str(&s(seg));
                }
                out
            }
        })
    }

    fn set_pathname<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_pathname)
    }

    /// `search` getter: "3. If url is null, or url's query is either null
    /// or the empty string, return the empty string. 4. Return '?', followed
    /// by url's query."
    fn search<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| match &u.query {
            Some(q) if !q.is_empty() => format!("?{}", s(q)),
            _ => String::new(),
        })
    }

    fn set_search<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_search)
    }

    /// `hash` getter: "3. If url is null, or url's fragment is either null
    /// or the empty string, return the empty string. 4. Return '#',
    /// followed by url's fragment."
    fn hash<'s>(scope: &mut Scope<'s>, this: ObjectKey) -> Result<String> {
        get_part(scope, this, |u| match &u.fragment {
            Some(f) if !f.is_empty() => format!("#{}", s(f)),
            _ => String::new(),
        })
    }

    fn set_hash<'s>(scope: &mut Scope<'s>, this: ObjectKey, value: String) -> Result<()> {
        set_part(scope, this, &value, setters::set_hash)
    }
}
