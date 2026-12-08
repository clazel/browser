//! The document a parser takes back (Phase 7 item 7.15): which facts of the
//! parse state's invariants ([`parser_inv`], [`reachable_inv`]) read the
//! document, a run-time test of them ([`doc_fits_exec`]), and the proof
//! that a parser whose invariants held keeps them with any document that
//! passes it ([`lemma_doc_swap`]).
//!
//! The parser lends its document to a page's scripts between two runs of
//! the tokenizer (`incremental::Lent`). The scripts may change it in any
//! way the DOM allows, through bindings that are not proven, so when the
//! document comes back nothing is known of it. Everything else in the parse
//! state (the insertion modes, the stack of open elements and the list of
//! active formatting elements as records, the pointers) is as the parser
//! left it, and the invariants' facts about those alone still hold; the
//! facts that read the document are tested here. They are:
//! - the document is well formed (`clazel_dom`'s `Arena::check_wf`);
//! - every record of the stack of open elements, of the list of active
//!   formatting elements, the head element pointer's `head` and the context
//!   element is an element of the document with the record's namespace and
//!   local name, and a `template` on the stack has template contents;
//! - the form element pointer and the redirection map name nodes of it, the
//!   map's target a fragment;
//! - every HTML `template` element with a child has template contents;
//! - every HTML element but the context element has attributes with no
//!   namespace and no prefix (what the parser's own attributes are: a script
//!   that calls `setAttributeNS` on an HTML element fails this).
//!
//! What the scripts did is not otherwise constrained: an element on the
//! stack may have been moved or removed from the tree, and the parser goes
//! on inserting into it, as the standard says it does.

use super::names::{tag_eq, tag_of_exec, u32s_eq};
#[allow(unused_imports)]
use super::spec::*;
use super::types::*;
use clazel_dom::exec::{Arena, ExecKind};
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// The element record `e` names an element of `d` with its namespace and
/// local name, and a `template` record one with template contents.
pub open spec fn elem_fits(d: Document, e: Elem) -> bool {
    &&& elem_in_doc(d, e)
    &&& (is_html(e, Tag::Template) ==> has_template_contents(d, e.id))
}

/// The facts of [`parser_inv`] and [`reachable_inv`] that read the
/// document, for the document `d` and the rest of the parse state `p` (its
/// own document is not read).
pub open spec fn doc_fits(d: Document, p: Parser) -> bool {
    &&& dom::wf(d)
    &&& forall|i: int| 0 <= i < p.open.len() ==> elem_fits(d, #[trigger] p.open[i])
    &&& forall|i: int|
        0 <= i < p.formatting.len() && (#[trigger] p.formatting[i]) is Entry ==> elem_in_doc(d, p.formatting[i]->Entry_elem)
    &&& match p.head {
        Some(h) => elem_in_doc(d, head_elem(h)),
        None => true,
    }
    &&& opt_valid(d, p.form)
    &&& match p.context {
        Some(c) => elem_in_doc(d, c),
        None => true,
    }
    &&& match p.redirect {
        Some((r, f)) => dom::valid(d, r) && dom::valid(d, f) && d.nodes[f as int].kind is DocumentFragment,
        None => true,
    }
    &&& forall|n: NodeId|
        dom::valid(d, n) && #[trigger] node_is_template(d, n) && d.nodes[n as int].children.len() > 0 ==> has_template_contents(
            d,
            n,
        )
    &&& crate::reachable::doc::html_plain(d, p.context)
}

/// A parser whose invariants hold keeps them with any document that
/// [`doc_fits`] it.
pub proof fn lemma_doc_swap(p: Parser, d: Document)
    requires
        parser_inv(p),
        reachable_inv(p),
        doc_fits(d, p),
    ensures
        parser_inv(Parser { doc: d, ..p }),
        reachable_inv(Parser { doc: d, ..p }),
{
    let q = Parser { doc: d, ..p };
    assert(q.open == p.open);
    assert(crate::termination::modes_ok(q) == crate::termination::modes_ok(p));
    assert forall|i: int| 0 <= i < q.open.len() implies elem_in_doc(q.doc, #[trigger] q.open[i]) by {
        assert(elem_fits(d, p.open[i]));
    }
    assert forall|i: int| 0 <= i < q.formatting.len() && (#[trigger] q.formatting[i]) is Entry implies elem_in_doc(
        q.doc,
        q.formatting[i]->Entry_elem,
    ) by {}
    assert(opt_valid(d, q.head));
    assert(ids_in_doc(q));
    assert(parser_wf(q));
    assert(tags_wf(q) == tags_wf(p));
    assert forall|i: int| 0 <= i < q.open.len() && is_html(#[trigger] q.open[i], Tag::Template) implies has_template_contents(
        q.doc,
        q.open[i].id,
    ) by {
        assert(elem_fits(d, p.open[i]));
    }
    assert(templates_wf(q));
    assert(parser_inv(q));
    if !p.stopped {
        reveal(crate::reachable::doc::dinv_of);
        assert(crate::reachable::doc::dinv(p));
        assert(shape(q));
        assert(root_ids(q));
        assert(cells_wf(q));
        assert(cell_ok(q) == cell_ok(p));
        assert forall|i: int| 0 <= i < q.open.len() implies crate::exec::frame::elem_ok(q.doc, #[trigger] q.open[i]) by {
            assert(elem_fits(d, p.open[i]));
        }
        assert(crate::exec::frame::open_ok(q.doc, q.open));
        assert(crate::reachable::doc::ctx_below(q.doc, q.open, q.head, q.context));
        assert(crate::reachable::doc::dinv(q));
        assert(reach_core(q));
    }
}

/// The record `e` names an element of `d` with its namespace and local
/// name ([`elem_in_doc`]).
fn elem_in_doc_exec(d: &Arena, e: &ExecElem) -> (r: bool)
    ensures
        r ==> elem_in_doc(d@, e@),
{
    if e.id >= d.len() {
        return false;
    }
    match d.kind(e.id) {
        ExecKind::Element { namespace: Some(ns), local_name, .. } => {
            super::types::ns_eq(ns, &e.ns) && u32s_eq(local_name.as_slice(), e.name.as_slice())
        },
        _ => false,
    }
}

/// [`elem_fits`].
fn elem_fits_exec(d: &Arena, e: &ExecElem) -> (r: bool)
    ensures
        r ==> elem_fits(d@, e@),
{
    if !elem_in_doc_exec(d, e) {
        return false;
    }
    if super::types::ns_eq(&e.ns, &Namespace::Html) && tag_eq(&e.tag, &Tag::Template) {
        matches!(d.kind(e.id), ExecKind::Element { template_contents: Some(_), .. })
    } else {
        true
    }
}

/// Every attribute has no namespace and no prefix.
fn attrs_plain_exec(attrs: &[clazel_dom::exec::ExecAttr]) -> (r: bool)
    ensures
        r ==> crate::independent::equivalence_body::attrs_plain(clazel_dom::exec::attrs_view(attrs@)),
{
    let mut i: usize = 0;
    while i < attrs.len()
        invariant
            i <= attrs@.len(),
            forall|k: int|
                0 <= k < i ==> (#[trigger] clazel_dom::exec::attrs_view(attrs@)[k]).namespace is None
                    && clazel_dom::exec::attrs_view(attrs@)[k].prefix is None,
        decreases attrs@.len() - i,
    {
        let a = match attrs.get(i) {
            Some(a) => a,
            None => return false,
        };
        if a.namespace.is_some() || a.prefix.is_some() {
            return false;
        }
        i = i.saturating_add(1);
    }
    true
}

/// [`doc_fits`], tested at run time: `true` only if `d` fits the parse
/// state `p` (whose own document is not read). Linear in the nodes, their
/// child links and attributes, and the parse state's lists.
pub fn doc_fits_exec(d: &Arena, p: &ParserBuf) -> (r: bool)
    ensures
        r ==> doc_fits(d@, p@),
{
    if !d.check_wf() {
        return false;
    }
    let n = d.len();
    let mut i: usize = 0;
    while i < p.open.len()
        invariant
            i <= p.open@.len(),
            forall|k: int| 0 <= k < i ==> elem_fits(d@, #[trigger] elems_view(p.open@)[k]),
        decreases p.open@.len() - i,
    {
        let e = match p.open.get(i) {
            Some(e) => e,
            None => return false,
        };
        if !elem_fits_exec(d, e) {
            return false;
        }
        i = i.saturating_add(1);
    }
    let mut i: usize = 0;
    while i < p.formatting.len()
        invariant
            i <= p.formatting@.len(),
            forall|k: int|
                0 <= k < i && (#[trigger] fmts_view(p.formatting@)[k]) is Entry ==> elem_in_doc(
                    d@,
                    fmts_view(p.formatting@)[k]->Entry_elem,
                ),
        decreases p.formatting@.len() - i,
    {
        let ok = match p.formatting.get(i) {
            Some(ExecFmt::Entry { elem, .. }) => elem_in_doc_exec(d, elem),
            _ => true,
        };
        if !ok {
            return false;
        }
        i = i.saturating_add(1);
    }
    if let Some(h) = p.head {
        if h >= n {
            return false;
        }
        let head: &[u32] = &[0x68u32, 0x65, 0x61, 0x64];
        match d.kind(h) {
            ExecKind::Element { namespace: Some(Namespace::Html), local_name, .. } => {
                if !u32s_eq(local_name.as_slice(), head) {
                    return false;
                }
                assert(head@ == seq![0x68u32, 0x65, 0x61, 0x64]);
            },
            _ => return false,
        }
    }
    if matches!(p.form, Some(f) if f >= n) {
        return false;
    }
    let ok = match &p.context {
        Some(c) => elem_in_doc_exec(d, c),
        None => true,
    };
    if !ok {
        return false;
    }
    if let Some((r, f)) = p.redirect {
        if r >= n || f >= n {
            return false;
        }
        match d.kind(f) {
            ExecKind::DocumentFragment { .. } => {},
            _ => return false,
        }
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == d@.nodes.len(),
            i <= n,
            forall|m: NodeId|
                0 <= m < i && #[trigger] node_is_template(d@, m) && d@.nodes[m as int].children.len() > 0 ==> has_template_contents(
                    d@,
                    m,
                ),
            forall|k: int|
                0 <= k < i && (opt_elem_view(p.context) is None || k != opt_elem_view(p.context)->Some_0.id) && (#[trigger] d@.nodes[k]).kind is Element
                    && d@.nodes[k].kind->Element_namespace == Some(Namespace::Html)
                    ==> crate::independent::equivalence_body::attrs_plain(d@.nodes[k].kind->Element_attributes),
        decreases n - i,
    {
        if let ExecKind::Element { namespace: Some(Namespace::Html), local_name, attributes, template_contents, .. } = d.kind(i) {
                if template_contents.is_none() && d.has_child(i) && tag_eq(&tag_of_exec(local_name.as_slice()), &Tag::Template) {
                    return false;
                }
                let skip = matches!(&p.context, Some(c) if c.id == i);
                if !skip && !attrs_plain_exec(attributes.as_slice()) {
                    return false;
                }
        }
        i = i.saturating_add(1);
    }
    proof {
        reveal(crate::reachable::doc::html_plain);
    }
    true
}

} // verus!
