//! Property access through inline caches (jit.md item J.10, eighth slice):
//! what the lowerings of `GetProp` and `SetProp` are about. The heap's
//! objects and the running function's inline-cache table are given a byte
//! layout in three more LIR regions, related to the bytecode machine's
//! abstract heap and cache tables; the per-op outcome is
//! [`super::spec::outcome_refines`] over the larger relation. Nothing here
//! runs and nothing is proven; the statement is
//! [`super::contract::lowers_p`], the lowerings and their proofs come after
//! it (CLAUDE.md rule 3).
//!
//! # Source
//!
//! - **jit.md, "Design choices"**: "Regions are the only memory. A blob is
//!   entered with a context register pointing at a fixed table of (base,
//!   bound) pairs: JS: the value stack (frames), the object arena, the
//!   inline-cache data and the constant pool." And: "Inline caches are
//!   **data** (shape id, slot index) in a region that the code reads."
//! - **jit.md, "J.10"**: "fast paths inline: [...] property get and set
//!   through inline cache data; everything else is an exit to the shared
//!   handler."
//! - **phase-7.md, "Shapes fixed here for the JIT"**: "Inline caches are
//!   data: a (shape id, slot index) table per site, in a region the code
//!   reads." "A heap reference is a `u32` arena index plus a `u16`
//!   generation."
//! - **`clazel-js-vm`'s `spec`**: `GetProp` and `SetProp`'s `fast_path`
//!   (a live property holder whose shape the site's cache entry names, the
//!   slot below the cell's slot count: [`js::ic_hit`]) and `fast_step` (read
//!   or write that slot).
//!
//! # Modelling choices
//!
//! These continue [`super::spec`]'s list (1 to 10).
//!
//! 11. **Three more regions.** Region 1 ([`obj_region`]) is the *object
//!     table*, region 2 ([`slot_region`]) the *slot store*, region 3
//!     ([`ic_region`]) the running function's inline-cache table. Region 0 is
//!     still the value stack. The four are disjoint ([`regions_apart`]), so a
//!     store into one leaves the others' bytes as they were. Phase 7 has not
//!     fixed a byte layout of the heap (7.5); this is the one the JIT's host
//!     keeps, and the relation below is all the code relies on.
//! 12. **An object-table entry is 32 bytes per arena index.** Entry `i` is at
//!     byte `32 i` of region 1 ([`entry_off`]), four little-endian words:
//!     `w0` is the reference to the live cell, `enc_ref(i, generation)`;
//!     `w1` holds the cell's shape id in its low 32 bits ([`shape_bits`]),
//!     and bit 32 is set for an array ([`array_bit`]); `w2` is the byte
//!     offset in region 2 of the cell's slot 0; `w3` is the cell's slot
//!     count. Slot `j` of the cell is the word at `w2 + 8 j` of region 2.
//!     Comparing a register with `w0` checks at once that it is a heap
//!     reference, to index `i`, of the live generation.
//! 13. **The relation is one-way: a described entry is the heap's
//!     ([`entry_rel`]).** An entry whose shape bits are not 0 describes a
//!     live property holder ([`js::is_prop_holder`]) with that shape, that
//!     reference, that many slots and those slot values. An entry whose
//!     shape bits are 0 says nothing, and nothing says that every holder is
//!     described: a cell the table does not describe is a cache miss, an
//!     exit to the handler, which is right by `step` when the fast path
//!     fails and by [`handler_complete`] when it holds (modelling choice 8).
//!     Shape id 0 is never a cache's ([`js::ic_hit`] requires a non-zero
//!     entry), so an empty entry never hits.
//! 14. **Described cells have disjoint slots** ([`slots_apart`]): a store
//!     into one cell's slot changes no other described cell's slots.
//! 15. **The inline-cache table of the running function** is region 3, 16
//!     bytes per site ([`ic_rel`]): the entry's shape, then its slot, each a
//!     little-endian word, and the region is exactly as large as the
//!     function's table. The host gives the table of the function it enters.
//! 16. **The object-table check exits with no operand.** Whether a
//!     register's arena index has an entry is LIR's `bounds_check` on
//!     region 1, whose failure is an exit with the handler's code and no
//!     operand (LIR's `bounds_check` exits with none). So
//!     [`outcome_refines_p`] also allows a handler exit with no operand; the
//!     host of the whole-function layout reads the `pc` from its own local
//!     anyway (`fnspec`'s modelling choice 11).
//! 17. **`SetProp` misses on an array.** The interpreter's own cache does not
//!     write an array's slots (an array's `length`, slot 0, is not an
//!     ordinary data property); the lowering exits there too, by comparing
//!     the whole of `w1` with the entry's shape, which fails when the array
//!     bit is set. The bytecode semantics' fast path does take an array, so
//!     that exit relies on [`handler_complete`].
//! 18. **The heap changes only as `step` says.** A `SetProp` changes the
//!     heap; [`outcome_refines_p`] relates LIR's result to `step`'s state,
//!     heap included, and asks that the parts LIR still does not represent
//!     (the code, the cache tables, the thrown value, the termination flag)
//!     are unchanged ([`same_unrep_p`]).

#[allow(unused_imports)]
use super::spec::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

// ============================================================================
// Section: the regions (modelling choice 11)
// ============================================================================

/// The LIR region of the object table.
pub open spec fn obj_region() -> lir::RegionId {
    1
}

/// The LIR region of the slot store.
pub open spec fn slot_region() -> lir::RegionId {
    2
}

/// The LIR region of the running function's inline-cache table.
pub open spec fn ic_region() -> lir::RegionId {
    3
}

/// The four regions exist and do not overlap.
pub open spec fn regions_apart(lay: lir::Layout) -> bool {
    &&& lay.len() >= 4
    &&& forall|r: int, q: int|
        #![trigger lay[r], lay[q]]
        0 <= r < 4 && 0 <= q < 4 && r != q ==> lay[r].base + lay[r].bound <= lay[q].base
            || lay[q].base + lay[q].bound <= lay[r].base
}

/// The little-endian word at byte `off` of region `r`.
pub open spec fn word(lay: lir::Layout, r: lir::RegionId, m: lir::Mem, off: nat) -> nat
    recommends
        r < lay.len(),
{
    lir::read_le(m, lay[r as int].base + off, 8)
}

// ============================================================================
// Section: the object table (modelling choices 12 to 14)
// ============================================================================

/// The byte offset of entry `i` of the object table.
pub open spec fn entry_off(i: nat) -> nat {
    32 * i
}

/// Word `k` (0 to 3) of entry `i` of the object table.
pub open spec fn ent(lay: lir::Layout, m: lir::Mem, i: nat, k: nat) -> nat {
    word(lay, obj_region(), m, entry_off(i) + 8 * k)
}

/// The shape id in an entry's `w1`: its low 32 bits.
pub open spec fn shape_bits(w1: nat) -> nat {
    w1 % 0x1_0000_0000
}

/// The bit of `w1` set for an array (modelling choice 17).
pub open spec fn array_bit() -> nat {
    0x1_0000_0000
}

/// Entry `i` is inside region 1.
pub open spec fn in_table(lay: lir::Layout, i: nat) -> bool {
    entry_off(i) + 32 <= lay[obj_region() as int].bound
}

/// Entry `i` describes a cell: it is in the table and its shape bits are not
/// 0 (modelling choice 13).
pub open spec fn described(lay: lir::Layout, m: lir::Mem, i: nat) -> bool {
    in_table(lay, i) && shape_bits(ent(lay, m, i, 1)) != 0
}

/// **What a described entry says** (modelling choices 12 and 13): the cell
/// at index `i` is live, a property holder, referred to by `w0`, of the
/// shape in `w1`'s low bits, with `w3` slots, slot `j` being the word at
/// `w2 + 8 j` of region 2, all inside region 2.
pub open spec fn entry_rel(lay: lir::Layout, h: js::Heap, m: lir::Mem, i: nat) -> bool {
    let w0 = ent(lay, m, i, 0);
    let w1 = ent(lay, m, i, 1);
    let w2 = ent(lay, m, i, 2);
    let w3 = ent(lay, m, i, 3);
    shape_bits(w1) != 0 ==> {
        &&& i < 0x1_0000_0000
        &&& h.cells.dom().contains(i as u32)
        &&& w0 == js::enc_ref(i as u32, h.cells[i as u32].generation) as nat
        &&& js::is_prop_holder(h.cells[i as u32])
        &&& h.cells[i as u32].shape == shape_bits(w1)
        &&& h.cells[i as u32].slots.len() == w3
        &&& w2 + 8 * w3 <= lay[slot_region() as int].bound
        &&& forall|j: int|
            #![trigger h.cells[i as u32].slots[j]]
            0 <= j < w3 ==> word(lay, slot_region(), m, (w2 + 8 * j) as nat)
                == h.cells[i as u32].slots[j] as nat
    }
}

/// The slot ranges of two different described entries do not overlap
/// (modelling choice 14).
pub open spec fn slots_apart(lay: lir::Layout, m: lir::Mem) -> bool {
    forall|i: nat, k: nat|
        #![trigger described(lay, m, i), described(lay, m, k)]
        described(lay, m, i) && described(lay, m, k) && i != k ==> ent(lay, m, i, 2) + 8 * ent(
            lay,
            m,
            i,
            3,
        ) <= ent(lay, m, k, 2) || ent(lay, m, k, 2) + 8 * ent(lay, m, k, 3) <= ent(lay, m, i, 2)
}

/// **The heap relation**: every entry inside region 1 is the heap's, and
/// the described cells' slots are apart.
pub open spec fn heap_rel(lay: lir::Layout, h: js::Heap, m: lir::Mem) -> bool {
    &&& forall|i: nat| #[trigger] in_table(lay, i) ==> entry_rel(lay, h, m, i)
    &&& slots_apart(lay, m)
}

// ============================================================================
// Section: the inline-cache table (modelling choice 15)
// ============================================================================

/// The inline-cache table of the function running in `s`.
pub open spec fn cur_ics(s: js::State) -> Seq<js::IcEntry> {
    s.ics[js::frame_code_id(s, s.fp) as int]
}

/// Region 3 holds the cache table `ics`: entry `k`'s shape at byte `16 k`,
/// its slot at `16 k + 8`, and nothing more.
pub open spec fn ic_rel(lay: lir::Layout, ics: Seq<js::IcEntry>, m: lir::Mem) -> bool {
    &&& lay[ic_region() as int].bound == 16 * ics.len()
    &&& forall|k: int|
        #![trigger ics[k]]
        0 <= k < ics.len() ==> word(lay, ic_region(), m, (16 * k) as nat) == ics[k].shape
            && word(lay, ic_region(), m, (16 * k + 8) as nat) == ics[k].slot
}

// ============================================================================
// Section: the relation and the outcome
// ============================================================================

/// **The state relation with the heap**: [`rel`] (the frame), the regions
/// apart, the object table and slot store holding the heap, and region 3
/// holding the running function's cache table.
pub open spec fn rel_p(lay: lir::Layout, s: js::State, st: lir::St) -> bool {
    &&& rel(lay, s, st)
    &&& regions_apart(lay)
    &&& heap_rel(lay, s.heap, st.mem)
    &&& ic_rel(lay, cur_ics(s), st.mem)
}

/// The parts of the bytecode state LIR still does not represent are the
/// same in `s` and `s2` (modelling choice 18; the heap is represented now).
pub open spec fn same_unrep_p(s: js::State, s2: js::State) -> bool {
    &&& s2.codes == s.codes
    &&& s2.ics == s.ics
    &&& s2.exception == s.exception
    &&& s2.terminate == s.terminate
}

/// The ops this slice lowers through the cache: `GetProp` and `SetProp`.
pub open spec fn prop_op(op: js::Op) -> bool {
    match op {
        js::Op::GetProp { .. } => true,
        js::Op::SetProp { .. } => true,
        _ => false,
    }
}

/// What LIR's outcome `o` of a lowering of `op` must be from `s`: as
/// [`outcome_refines`], over [`rel_p`] and [`same_unrep_p`], and with a
/// handler exit allowed to carry no operand (modelling choice 16).
pub open spec fn outcome_refines_p(
    lay: lir::Layout,
    s: js::State,
    op: js::Op,
    lbl: nat,
    o: lir::Outcome,
) -> bool {
    match o {
        lir::Outcome::Normal(st2) => {
            let s2 = js::fast_step(s, op);
            &&& js::fast_path(s, op)
            &&& js::step(s, op) == s2
            &&& s2.pc == s.pc + 1
            &&& st2.stack == Seq::<lir::Val>::empty()
            &&& rel_p(lay, s2, st2)
            &&& same_unrep_p(s, s2)
        },
        lir::Outcome::Branch(l, st2) => {
            let s2 = js::fast_step(s, op);
            &&& js::fast_path(s, op)
            &&& js::step(s, op) == s2
            &&& l == lbl
            &&& jump_target(op) == Some(s2.pc)
            &&& st2.stack == Seq::<lir::Val>::empty()
            &&& rel_p(lay, s2, st2)
            &&& same_unrep_p(s, s2)
        },
        lir::Outcome::Exit(c, vals, st2) => {
            &&& c == handler_index(js::op_handler(op))
            &&& (vals == seq![lir::Val::I32(s.pc as u32)] || vals == Seq::<lir::Val>::empty())
            &&& rel_p(lay, s, st2)
            &&& js::handler(js::op_handler(op), s, op) == js::step(s, op)
        },
        _ => false,
    }
}

} // verus!
