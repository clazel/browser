//! The executable parser: [`parse`].
//!
//! The recursive-descent parser ([`crate::parser`] and its grammar modules)
//! proposes an arena; [`compact`] drops the nodes the cover grammars left
//! behind; [`crate::early`] rejects what §16's early errors reject;
//! [`crate::check::finish`] (proven) accepts the arena only if it is well
//! formed, inside the source text and within [`MAX_DEPTH`].

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use crate::api::ParseError;
use crate::arena_d::{Derivation, check_derivation_canon};
use crate::ast::{Ast, Node, NodeKind};
pub use crate::early::EvalContext;
use crate::parser::Parser;
use crate::spec::{MAX_DEPTH, SourceGoal};

/// Whether parsing and compiling stay on the calling thread. See [`set_inline`].
static INLINE: AtomicBool = AtomicBool::new(false);
/// How many big-stack threads [`parse_checked_early`] and the compiler have made.
static SPAWNED: AtomicUsize = AtomicUsize::new(0);

/// An embedder that cannot make a thread (a sandboxed renderer, whose seccomp
/// filter kills the process at `clone`) sets this before it is confined: large
/// sources are then parsed, and large programs compiled, on the calling thread,
/// as they already are when no thread can be had (`Err(_) => run()`), so the
/// calling thread's stack must be big enough for `MAX_DEPTH`. The default is
/// off: nothing changes for anyone who does not call it.
pub fn set_inline(on: bool) {
    INLINE.store(on, Ordering::Relaxed);
}

/// Whether [`set_inline`] is on.
pub fn inline() -> bool {
    INLINE.load(Ordering::Relaxed)
}

/// Counts one big-stack thread made (the parser's and the compiler's helpers
/// call it just before they spawn), so a test can see that none was.
pub fn note_big_stack_thread() {
    SPAWNED.fetch_add(1, Ordering::Relaxed);
}

/// How many big-stack threads have been made so far in this process.
pub fn big_stack_threads() -> usize {
    SPAWNED.load(Ordering::Relaxed)
}

/// Parses `src` (code points) as a `Script` or `Module`.
///
/// Total: every `src` and `goal` has a result. See the crate header for what
/// of [`crate::contract::parse_ensures`] is proven and what is only tested.
pub fn parse(src: &[u32], goal: SourceGoal) -> Result<Ast, ParseError> {
    parse_checked(src, goal).map(|(ast, _)| ast)
}

/// [`parse`], and what [`crate::arena_d::check_derivation_canon`] found of the arena:
/// `Failed` (a covered node the grammar does not derive) is an error, so an `Ok`
/// with `Verified` carries a proof of `spec::derives_root` (modulo the lexer), and
/// with `Unsupported` is only tested.
pub fn parse_checked(src: &[u32], goal: SourceGoal) -> Result<(Ast, Derivation), ParseError> {
    parse_checked_early(src, goal).map(|(ast, d, _)| (ast, d))
}

/// [`parse_checked`], and what [`crate::arena_early::check_early_canon`] found of the arena:
/// `Verified` (the third component) means the arena has no early error
/// (`spec::early_errors_ok`), so `Verified` in both means `spec::is_valid_parse` holds, modulo
/// the assumptions of [`crate::arena_d`]; `Unsupported` that a rule or node kind is not covered.
pub fn parse_checked_early(
    src: &[u32],
    goal: SourceGoal,
) -> Result<(Ast, Derivation, Derivation), ParseError> {
    parse_checked_in(src, goal, &EvalContext::default(), MAX_DEPTH)
}

/// [`parse`], with the embedder's nesting limit (phase-7.md 7.19): a tree
/// higher than `max_height` (or than [`MAX_DEPTH`], whichever is smaller) is
/// [`ParseError::TooDeep`]. The recursion stops at that limit too, so the
/// host stack a parse takes, and the stack the early errors and the compiler
/// take over the tree, are bounded by `max_height`: an embedder that parses
/// inline ([`set_inline`]) on a small stack chooses a limit that stack holds.
pub fn parse_within(src: &[u32], goal: SourceGoal, max_height: usize) -> Result<Ast, ParseError> {
    parse_checked_in(src, goal, &EvalContext::default(), max_height).map(|(ast, _, _)| ast)
}

/// [`parse_eval`] with the embedder's nesting limit, as [`parse_within`].
pub fn parse_eval_within(
    src: &[u32],
    cx: &EvalContext,
    max_height: usize,
) -> Result<Ast, ParseError> {
    parse_checked_in(src, SourceGoal::Script, cx, max_height).map(|(ast, _, _)| ast)
}

/// The height of a parsed tree: the most nodes on a path from the root to a
/// leaf, which is what [`MAX_DEPTH`] bounds. Every child comes before its
/// parent in the arena, so one pass in order sees each child first; there is
/// no recursion, so the host stack does not depend on the tree.
pub fn height(ast: &Ast) -> usize {
    let mut heights: Vec<usize> = Vec::with_capacity(ast.nodes.len());
    for node in &ast.nodes {
        let below = node
            .children
            .iter()
            .filter_map(|&c| usize::try_from(c).ok().and_then(|c| heights.get(c)))
            .copied()
            .max()
            .unwrap_or(0);
        heights.push(below.saturating_add(1));
    }
    usize::try_from(ast.root)
        .ok()
        .and_then(|r| heights.get(r))
        .copied()
        .unwrap_or(0)
}

/// Parses `src` as eval code (ECMA-262 §19.2.1.1 PerformEval step 11.a: "Let
/// script be ParseText(x, Script)"), with the early errors that steps 11.e to
/// 11.h and the strictness that step 12 give for the caller `cx`
/// ([`crate::early::check_in`]). An indirect eval passes
/// `EvalContext::default()`, which is [`parse`] with the `Script` goal.
///
/// Not part of [`crate::spec`], whose early errors are a `Script`'s with no
/// caller: this entry is only tested (`tests/parser.rs`), as the early errors
/// are.
pub fn parse_eval(src: &[u32], cx: &EvalContext) -> Result<Ast, ParseError> {
    parse_checked_in(src, SourceGoal::Script, cx, MAX_DEPTH).map(|(ast, _, _)| ast)
}

fn parse_checked_in(
    src: &[u32],
    goal: SourceGoal,
    cx: &EvalContext,
    max_height: usize,
) -> Result<(Ast, Derivation, Derivation), ParseError> {
    // Recursion is bounded by `MAX_DEPTH` nested nodes, each a few frames; a
    // thread with room for that is cheaper than a stack overflow. Short
    // sources cannot nest that deep.
    const SMALL: usize = 64;
    if src.len() <= SMALL || inline() {
        return parse_inner(src, goal, cx, max_height);
    }
    let run = || parse_inner(src, goal, cx, max_height);
    note_big_stack_thread();
    std::thread::scope(|s| {
        match std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn_scoped(s, run)
        {
            Ok(h) => h.join().unwrap_or(Err(ParseError::Syntax)),
            // No thread to be had: parse here, on the stack this thread has.
            Err(_) => run(),
        }
    })
}

fn parse_inner(
    src: &[u32],
    goal: SourceGoal,
    cx: &EvalContext,
    max_height: usize,
) -> Result<(Ast, Derivation, Derivation), ParseError> {
    let module = goal == SourceGoal::Module;
    let max_height = max_height.min(MAX_DEPTH);
    let mut p = Parser::new(src, module)?;
    p.max_nest = max_height.saturating_mul(4);
    let root = p.parse_program()?;
    if p.reachable_bad(root) {
        return Err(ParseError::Syntax);
    }
    let nodes = compact(std::mem::take(&mut p.nodes), root);
    // The arena check first: it bounds the height, which bounds the recursion of
    // the early errors.
    let ast = crate::check::finish(nodes, src.len())?;
    if max_height < MAX_DEPTH && height(&ast) > max_height {
        return Err(ParseError::TooDeep);
    }
    crate::early::check_in(src, &ast, module, cx)?;
    let mut gaps = vec![crate::spec::Ins::None; p.rec.len().saturating_add(1)];
    for (at, ins) in p.gap_events.iter() {
        if let Some(g) = gaps.get_mut(*at) {
            *g = *ins;
        }
    }
    let d = check_derivation_canon(src, &ast.nodes, &p.rec, &gaps, module);
    if d == Derivation::Failed {
        return Err(ParseError::Syntax);
    }
    let early = crate::arena_early::check_early_canon(src, &ast.nodes, &p.rec, &gaps, module);
    Ok((ast, d, early))
}

/// The nodes reachable from `root`, in their original order, renumbered. The
/// order keeps every child before its parent.
pub fn compact(nodes: Vec<Node>, root: u32) -> Vec<Node> {
    let mut keep = vec![false; nodes.len()];
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        let Some(k) = keep.get_mut(id as usize) else {
            continue;
        };
        if *k {
            continue;
        }
        *k = true;
        if let Some(n) = nodes.get(id as usize) {
            stack.extend(n.children.iter().copied());
        }
    }
    let mut remap = vec![u32::MAX; nodes.len()];
    let mut next: u32 = 0;
    for (i, k) in keep.iter().enumerate() {
        if *k {
            if let Some(r) = remap.get_mut(i) {
                *r = next;
            }
            next = next.saturating_add(1);
        }
    }
    let mut out = Vec::new();
    for (i, mut n) in nodes.into_iter().enumerate() {
        if keep.get(i).copied().unwrap_or(false) {
            for c in n.children.iter_mut() {
                *c = remap.get(*c as usize).copied().unwrap_or(u32::MAX);
            }
            out.push(n);
        }
    }
    out
}

/// Whether the node is a root kind.
pub fn is_root_kind(k: NodeKind) -> bool {
    matches!(k, NodeKind::Script | NodeKind::Module)
}
