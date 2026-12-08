//! `Arena::check_wf` (Phase 7 item 7.15): [`wf`] tested at run time, proven
//! to meet `check_wf_contract::check_wf_ensures` (an answer of `true` means
//! the arena is well formed).
//!
//! It reads the arena through its public readers only (`len`, `kind`,
//! `parent`, `children`), in time and memory linear in the number of nodes
//! and child links:
//! 1. each node's own facts: node 0 is the document node and has no parent,
//!    no other node is a document, a parent is a node, only documents,
//!    elements and fragments have children, a fragment has no parent, a
//!    template's contents and a fragment's host point at each other, a form
//!    owner is a node;
//! 2. each child link: the child is a node whose parent is the node that
//!    lists it, and no node is listed twice (in the whole arena, so in no
//!    list twice), each listed node marked;
//! 3. every node with a parent is marked: so its parent lists it;
//! 4. acyclicity: a walk down the child links from every node with no
//!    parent reaches every node, each once. The witness `wf_with` asks for
//!    (each node's path from its root) is built, as ghost state, along the
//!    walk.
//!
//! A cycle of parents has no node without a parent, so the walk never
//! reaches it and the answer is `false`.

#[cfg(verus_only)]
use super::check_wf_contract::*;
use super::exec::{Arena, ExecKind, MAX_NODES};
#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Node `i`'s own facts (step 1): the conjuncts of [`wf_with`] about one
/// node that need no other list.
pub open spec fn node_local(d: Document, i: int) -> bool {
    let n = d.nodes.len();
    &&& i > 0 ==> !(d.nodes[i].kind is Document)
    &&& d.nodes[i].parent is Some ==> d.nodes[i].parent->Some_0 < n
    &&& d.nodes[i].children.len() > 0 ==> may_have_children(d.nodes[i].kind)
    &&& d.nodes[i].kind is DocumentFragment ==> d.nodes[i].parent is None
    &&& d.nodes[i].kind is Element && d.nodes[i].kind->Element_template_contents is Some ==> {
        let f = d.nodes[i].kind->Element_template_contents->Some_0;
        &&& f < n
        &&& d.nodes[f as int].kind is DocumentFragment
        &&& d.nodes[f as int].kind->DocumentFragment_host == Some(i as NodeId)
    }
    &&& d.nodes[i].kind is DocumentFragment && d.nodes[i].kind->DocumentFragment_host is Some ==> {
        let h = d.nodes[i].kind->DocumentFragment_host->Some_0;
        &&& h < n
        &&& d.nodes[h as int].kind is Element
        &&& d.nodes[h as int].kind->Element_template_contents == Some(i as NodeId)
    }
    &&& d.nodes[i].kind is Element && d.nodes[i].kind->Element_form_owner is Some ==> d.nodes[i].kind->Element_form_owner->Some_0
        < n
}

/// Node `i`'s child links (step 2): each child is a node whose parent is
/// `i`, and none is listed twice.
pub open spec fn kids_ok(d: Document, i: int) -> bool {
    &&& forall|j: int|
        0 <= j < d.nodes[i].children.len() ==> {
            let c = #[trigger] d.nodes[i].children[j];
            &&& c < d.nodes.len()
            &&& d.nodes[c as int].parent == Some(i as NodeId)
        }
    &&& d.nodes[i].children.no_duplicates()
}

/// Node `c` is among its parent's children, at index `j`.
pub open spec fn listed_at(d: Document, c: int, j: int) -> bool {
    &&& d.nodes[c].parent is Some
    &&& d.nodes[c].parent->Some_0 < d.nodes.len()
    &&& 0 <= j < d.nodes[d.nodes[c].parent->Some_0 as int].children.len()
    &&& d.nodes[d.nodes[c].parent->Some_0 as int].children[j] == c as NodeId
}

/// The path equation of [`wf_with`] for node `c`, over a partial map of
/// paths.
pub open spec fn path_eq(d: Document, paths: Map<int, Seq<NodeId>>, c: int) -> bool {
    &&& paths.dom().contains(c)
    &&& match d.nodes[c].parent {
        None => paths[c] == seq![c as NodeId],
        Some(p) => paths.dom().contains(p as int) && paths[c] == paths[p as int].push(c as NodeId),
    }
}

/// `v[i]`.
fn flag(v: &[bool], i: usize) -> (r: bool)
    requires
        i < v@.len(),
    ensures
        r == v@[i as int],
{
    match v.get(i) {
        Some(b) => *b,
        None => true,
    }
}

/// Step 1 for node `i`.
fn check_local(a: &Arena, i: usize) -> (r: bool)
    requires
        i < a@.nodes.len(),
    ensures
        r ==> node_local(a@, i as int),
{
    let n = a.len();
    let k = a.kind(i);
    let par = a.parent(i);
    if i > 0 && matches!(k, ExecKind::Document { .. }) {
        return false;
    }
    if matches!(par, Some(p) if p >= n) {
        return false;
    }
    if a.has_child(i) {
        match k {
            ExecKind::Document { .. } | ExecKind::Element { .. } | ExecKind::DocumentFragment { .. } => {},
            _ => return false,
        }
    }
    match k {
        ExecKind::DocumentFragment { host } => {
            if par.is_some() {
                return false;
            }
            if let Some(h) = host {
                let h = *h;
                if h >= n {
                    return false;
                }
                match a.kind(h) {
                    ExecKind::Element { template_contents, .. } => {
                        if *template_contents != Some(i) {
                            return false;
                        }
                    },
                    _ => return false,
                }
            }
        },
        ExecKind::Element { template_contents, form_owner, .. } => {
            if let Some(f) = template_contents {
                let f = *f;
                if f >= n {
                    return false;
                }
                match a.kind(f) {
                    ExecKind::DocumentFragment { host } => {
                        if *host != Some(i) {
                            return false;
                        }
                    },
                    _ => return false,
                }
            }
            if matches!(form_owner, Some(f) if *f >= n) {
                return false;
            }
        },
        _ => {},
    }
    true
}

/// What the first checks establish about the arena as a whole.
pub open spec fn head_facts(d: Document) -> bool {
    &&& 1 <= d.nodes.len() <= max_nodes()
    &&& d.nodes[0].kind is Document
    &&& d.nodes[0].parent is None
}

/// Steps 1 to 3 have passed: every node's own facts and child links, and
/// every node with a parent is listed by it.
pub open spec fn steps_done(d: Document) -> bool {
    &&& head_facts(d)
    &&& forall|k: int| 0 <= k < d.nodes.len() ==> #[trigger] node_local(d, k)
    &&& forall|k: int| 0 <= k < d.nodes.len() ==> #[trigger] kids_ok(d, k)
    &&& forall|c: int|
        0 <= c < d.nodes.len() && (#[trigger] d.nodes[c]).parent is Some ==> d.nodes[d.nodes[c].parent->Some_0 as int].children.contains(
            c as NodeId,
        )
}

/// Steps 1 to 3 and a path for every node give [`wf`].
proof fn lemma_wf(d: Document, paths: Map<int, Seq<NodeId>>)
    requires
        steps_done(d),
        forall|c: int| 0 <= c < d.nodes.len() ==> #[trigger] path_eq(d, paths, c),
    ensures
        wf(d),
{
    let n = d.nodes.len();
    let ps = Seq::new(n, |c: int| paths[c]);
    assert forall|i: int| 0 < i < n implies !(#[trigger] d.nodes[i].kind is Document) by {
        assert(node_local(d, i));
    }
    assert forall|i: int| 0 <= i < n && (#[trigger] d.nodes[i]).parent is Some implies {
        let p = d.nodes[i].parent->Some_0;
        &&& p < n
        &&& d.nodes[p as int].children.contains(i as NodeId)
    } by {
        assert(node_local(d, i));
    }
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < d.nodes[i].children.len() implies {
        let c = (#[trigger] d.nodes[i].children[j]);
        &&& c < n
        &&& d.nodes[c as int].parent == Some(i as NodeId)
    } by {
        assert(kids_ok(d, i));
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] d.nodes[i]).children.no_duplicates() by {
        assert(kids_ok(d, i));
    }
    assert forall|i: int| 0 <= i < n && (#[trigger] d.nodes[i]).children.len() > 0 implies may_have_children(d.nodes[i].kind) by {
        assert(node_local(d, i));
    }
    assert forall|i: int| 0 <= i < n && (#[trigger] d.nodes[i]).kind is DocumentFragment implies d.nodes[i].parent is None by {
        assert(node_local(d, i));
    }
    assert forall|i: int|
        0 <= i < n && (#[trigger] d.nodes[i]).kind is Element && d.nodes[i].kind->Element_template_contents is Some implies {
        let f = d.nodes[i].kind->Element_template_contents->Some_0;
        &&& f < n
        &&& d.nodes[f as int].kind is DocumentFragment
        &&& d.nodes[f as int].kind->DocumentFragment_host == Some(i as NodeId)
    } by {
        assert(node_local(d, i));
    }
    assert forall|i: int|
        0 <= i < n && (#[trigger] d.nodes[i]).kind is DocumentFragment && d.nodes[i].kind->DocumentFragment_host is Some implies {
        let h = d.nodes[i].kind->DocumentFragment_host->Some_0;
        &&& h < n
        &&& d.nodes[h as int].kind is Element
        &&& d.nodes[h as int].kind->Element_template_contents == Some(i as NodeId)
    } by {
        assert(node_local(d, i));
    }
    assert forall|i: int|
        0 <= i < n && (#[trigger] d.nodes[i]).kind is Element && d.nodes[i].kind->Element_form_owner is Some implies d.nodes[i].kind->Element_form_owner->Some_0
        < n by {
        assert(node_local(d, i));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] ps[i] == match d.nodes[i].parent {
        None => seq![i as NodeId],
        Some(p) => ps[p as int].push(i as NodeId),
    } by {
        assert(node_local(d, i));
        assert(path_eq(d, paths, i));
    }
    assert(wf_with(d, ps));
}

impl Arena {
    /// Whether the arena is well formed ([`wf`]), tested at run time
    /// (`check_wf_contract::check_wf_ensures`: `true` only if it is). See
    /// the module documentation for the steps.
    pub fn check_wf(&self) -> (r: bool)
        ensures
            check_wf_ensures(self@, r),
    {
        let ghost d = self@;
        let n = self.len();
        if n == 0 || n > MAX_NODES {
            return false;
        }
        match self.kind(0) {
            ExecKind::Document { .. } => {},
            _ => return false,
        }
        if self.parent(0).is_some() {
            return false;
        }
        assert(head_facts(d));
        // Steps 1 and 2.
        let mut seen: Vec<bool> = Vec::new();
        let mut z: usize = 0;
        while z < n
            invariant
                z <= n,
                seen@.len() == z,
                forall|c: int| 0 <= c < z ==> !(#[trigger] seen@[c]),
            decreases n - z,
        {
            seen.push(false);
            z = z.saturating_add(1);
        }
        let ghost mut pos: Map<int, int> = Map::empty();
        let mut i: usize = 0;
        while i < n
            invariant
                d == self@,
                n == d.nodes.len(),
                head_facts(d),
                i <= n,
                seen@.len() == n,
                forall|k: int| 0 <= k < i ==> #[trigger] node_local(d, k),
                forall|k: int| 0 <= k < i ==> #[trigger] kids_ok(d, k),
                forall|c: int| 0 <= c < n && #[trigger] seen@[c] ==> pos.dom().contains(c) && listed_at(d, c, pos[c]),
            decreases n - i,
        {
            if !check_local(self, i) {
                return false;
            }
            let kids = self.children(i);
            let mut j: usize = 0;
            while j < kids.len()
                invariant
                    d == self@,
                    n == d.nodes.len(),
                    i < n,
                    kids@ == d.nodes[i as int].children,
                    j <= kids@.len(),
                    seen@.len() == n,
                    forall|c: int| 0 <= c < n && #[trigger] seen@[c] ==> pos.dom().contains(c) && listed_at(d, c, pos[c]),
                    forall|q: int|
                        0 <= q < j ==> {
                            let c = #[trigger] kids@[q];
                            &&& c < n
                            &&& d.nodes[c as int].parent == Some(i as NodeId)
                            &&& seen@[c as int]
                        },
                    forall|q1: int, q2: int| 0 <= q1 < j && 0 <= q2 < j && q1 != q2 ==> kids@[q1] != kids@[q2],
                decreases kids@.len() - j,
            {
                let c = match kids.get(j) {
                    Some(c) => *c,
                    None => return false,
                };
                if c >= n {
                    return false;
                }
                if self.parent(c) != Some(i) {
                    return false;
                }
                if flag(seen.as_slice(), c) {
                    return false;
                }
                proof {
                    assert forall|q: int| 0 <= q < j implies kids@[q] != c by {
                        assert(seen@[kids@[q] as int]);
                    }
                }
                seen.set(c, true);
                proof {
                    pos = pos.insert(c as int, j as int);
                    assert(listed_at(d, c as int, j as int));
                }
                j = j.saturating_add(1);
            }
            proof {
                assert(d.nodes[i as int].children.no_duplicates());
                assert(kids_ok(d, i as int));
            }
            i = i.saturating_add(1);
        }
        // Step 3.
        let mut i: usize = 0;
        while i < n
            invariant
                d == self@,
                n == d.nodes.len(),
                head_facts(d),
                i <= n,
                seen@.len() == n,
                forall|k: int| 0 <= k < n ==> #[trigger] node_local(d, k),
                forall|k: int| 0 <= k < n ==> #[trigger] kids_ok(d, k),
                forall|c: int| 0 <= c < n && #[trigger] seen@[c] ==> pos.dom().contains(c) && listed_at(d, c, pos[c]),
                forall|c: int|
                    0 <= c < i && (#[trigger] d.nodes[c]).parent is Some ==> d.nodes[d.nodes[c].parent->Some_0 as int].children.contains(
                        c as NodeId,
                    ),
            decreases n - i,
        {
            if self.parent(i).is_some() {
                if !flag(seen.as_slice(), i) {
                    return false;
                }
                proof {
                    let p = d.nodes[i as int].parent->Some_0;
                    assert(listed_at(d, i as int, pos[i as int]));
                    assert(d.nodes[p as int].children[pos[i as int]] == i as NodeId);
                }
            }
            i = i.saturating_add(1);
        }
        assert(steps_done(d));
        // Step 4: the walk, from the nodes with no parent.
        let mut visited: Vec<bool> = Vec::new();
        let mut queue: Vec<usize> = Vec::new();
        let ghost mut paths: Map<int, Seq<NodeId>> = Map::empty();
        let mut i: usize = 0;
        while i < n
            invariant
                d == self@,
                n == d.nodes.len(),
                steps_done(d),
                i <= n,
                visited@.len() == i,
                queue@.len() <= i,
                forall|q: int| 0 <= q < queue@.len() ==> #[trigger] queue@[q] < i && visited@[queue@[q] as int],
                forall|c: int| 0 <= c < i && #[trigger] visited@[c] ==> path_eq(d, paths, c),
                forall|c: int| #[trigger] paths.dom().contains(c) ==> 0 <= c < i && visited@[c],
            decreases n - i,
        {
            if self.parent(i).is_none() {
                let ghost p0 = paths;
                let ghost v0 = visited@;
                visited.push(true);
                queue.push(i);
                proof {
                    paths = p0.insert(i as int, seq![i as NodeId]);
                    assert forall|c: int| 0 <= c < i + 1 && #[trigger] visited@[c] implies path_eq(d, paths, c) by {
                        if c != i {
                            assert(v0[c]);
                            assert(path_eq(d, p0, c));
                            if let Some(p) = d.nodes[c].parent {
                                assert(p0.dom().contains(p as int));
                            }
                        }
                    }
                    assert forall|q: int| 0 <= q < queue@.len() implies #[trigger] queue@[q] < i + 1 && visited@[queue@[q] as int] by {
                        if q < queue@.len() - 1 {
                            assert(v0[queue@[q] as int]);
                        }
                    }
                }
            } else {
                let ghost v0 = visited@;
                visited.push(false);
                proof {
                    assert forall|q: int| 0 <= q < queue@.len() implies #[trigger] queue@[q] < i + 1 && visited@[queue@[q] as int] by {
                        assert(v0[queue@[q] as int]);
                    }
                    assert forall|c: int| 0 <= c < i + 1 && #[trigger] visited@[c] implies path_eq(d, paths, c) by {
                        assert(v0[c]);
                    }
                }
            }
            i = i.saturating_add(1);
        }
        let mut k: usize = 0;
        while k < queue.len()
            invariant
                d == self@,
                n == d.nodes.len(),
                steps_done(d),
                visited@.len() == n,
                queue@.len() <= n,
                k <= queue@.len(),
                forall|q: int| 0 <= q < queue@.len() ==> #[trigger] queue@[q] < n && visited@[queue@[q] as int],
                forall|c: int| 0 <= c < n && #[trigger] visited@[c] ==> path_eq(d, paths, c),
                forall|c: int| #[trigger] paths.dom().contains(c) ==> 0 <= c < n && visited@[c],
            decreases n - k,
        {
            let x = match queue.get(k) {
                Some(x) => *x,
                None => return false,
            };
            let kids = self.children(x);
            let mut j: usize = 0;
            while j < kids.len()
                invariant
                    d == self@,
                    n == d.nodes.len(),
                    steps_done(d),
                    x < n,
                    visited@[x as int],
                    kids@ == d.nodes[x as int].children,
                    j <= kids@.len(),
                    visited@.len() == n,
                    queue@.len() <= n,
                    k < queue@.len(),
                    forall|q: int| 0 <= q < queue@.len() ==> #[trigger] queue@[q] < n && visited@[queue@[q] as int],
                    forall|c: int| 0 <= c < n && #[trigger] visited@[c] ==> path_eq(d, paths, c),
                    forall|c: int| #[trigger] paths.dom().contains(c) ==> 0 <= c < n && visited@[c],
                decreases kids@.len() - j,
            {
                let c = match kids.get(j) {
                    Some(c) => *c,
                    None => return false,
                };
                if c >= n || flag(visited.as_slice(), c) || queue.len() >= n {
                    return false;
                }
                if self.parent(c) != Some(x) {
                    return false;
                }
                let ghost p0 = paths;
                let ghost v0 = visited@;
                proof {
                    assert(path_eq(d, p0, x as int));
                    paths = p0.insert(c as int, p0[x as int].push(c as NodeId));
                }
                visited.set(c, true);
                queue.push(c);
                proof {
                    assert forall|y: int| 0 <= y < n && #[trigger] visited@[y] implies path_eq(d, paths, y) by {
                        if y == c {
                            assert(paths[x as int] == p0[x as int]);
                        } else {
                            assert(v0[y]);
                            assert(path_eq(d, p0, y));
                            if let Some(p) = d.nodes[y].parent {
                                assert(p0.dom().contains(p as int));
                                assert(p as int != c as int);
                            }
                        }
                    }
                    assert forall|q: int| 0 <= q < queue@.len() implies #[trigger] queue@[q] < n && visited@[queue@[q] as int] by {
                        if q < queue@.len() - 1 {
                            assert(v0[queue@[q] as int]);
                        }
                    }
                }
                j = j.saturating_add(1);
            }
            k = k.saturating_add(1);
        }
        let mut i: usize = 0;
        while i < n
            invariant
                visited@.len() == n,
                i <= n,
                forall|c: int| 0 <= c < i ==> #[trigger] visited@[c],
            decreases n - i,
        {
            if !flag(visited.as_slice(), i) {
                return false;
            }
            i = i.saturating_add(1);
        }
        proof {
            assert forall|c: int| 0 <= c < n implies #[trigger] path_eq(d, paths, c) by {
                assert(visited@[c]);
            }
            lemma_wf(d, paths);
        }
        true
    }
}

} // verus!
