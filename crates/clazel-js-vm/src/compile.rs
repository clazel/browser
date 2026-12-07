//! The compiler from the AST to bytecode (phase-7.md item 7.7, first to fourth
//! slice): [`compile_script`] and [`compile_module`].
//!
//! # What it compiles
//!
//! - **Expressions:** literals (numbers, BigInts, strings, `true`, `false`,
//!   `null`, regular expressions), identifiers, `this`, the unary, binary,
//!   logical, conditional and comma operators, assignment (simple, compound,
//!   logical and destructuring), `++` and `--`, calls and `new` (with spread
//!   arguments), direct `eval`, member access, optional chaining, object
//!   literals (data properties, methods, accessors, computed names, spread and
//!   `__proto__:`) and array literals (with spread), template literals and
//!   tagged templates, function, arrow function, generator and async function
//!   expressions, class expressions, `yield`, `yield*` and `await`, `super`
//!   properties and `super()`, `new.target`, private names (`o.#x`, `#x in o`);
//!   `typeof` and `delete` of an identifier, unary `+` as `ToNumber`.
//! - **Statements:** `var`, `let` and `const` with temporal-dead-zone checks and
//!   binding patterns, blocks, `if`, `while`, `do`-`while` and `for`, `for`-`in`,
//!   `for`-`of` and `for await` (with iterator closing), `switch`, `with`, labels,
//!   `break`, `continue`, `return`, `throw`, `try`/`catch`/`finally` (with a
//!   pattern as the `catch` parameter), function, generator, async and class
//!   declarations, with Annex B.3.3's block-level hoisting.
//! - **Functions:** default and rest parameters and patterns as parameters (with
//!   a separate environment for the body when the parameters have expressions),
//!   the mapped and unmapped `arguments` object (and a `var arguments` that
//!   shares it); generators, async functions, async arrow functions and async
//!   generators, and their methods; classes with fields, methods, accessors,
//!   static members and blocks, private names, `extends` and the default
//!   constructors; NamedEvaluation of anonymous functions and classes with a
//!   name known at compile time.
//! - **Closures:** scope analysis ([`crate::scope`]) puts a binding that no
//!   inner function refers to in a register and a captured one in a slot of an
//!   environment object that its scope creates on entry.
//! - **Modules** ([`compile_module`], §16.2): the body of a module and the static
//!   record the runtime links ([`crate::module`]): requested modules, import,
//!   local, indirect and star export entries, the module environment's bindings
//!   (every binding of the module scope has a slot, so other modules can reach
//!   an export), `import` bindings read by [`Instr::GetImportBinding`] and
//!   immutable, namespace imports, `export default` (an expression, an
//!   anonymous function or class, with NamedEvaluation to `"default"`), and
//!   top-level `await` (the body is an async function body). `import(...)` and
//!   `import.meta` are [`Instr::ImportCall`] and [`Instr::ImportMeta`], in scripts
//!   and modules alike.
//! - **The rest of the fourth slice:** `delete` of an optional chain, direct
//!   `eval` with a spread argument ([`Instr::DirectEvalSpread`]), and a function
//!   declaration as the body of an `if` (Annex B.3.4†, treated as in a block of
//!   its own) or of a label.
//! - **Code compiled at run time** (`eval`): [`compile_eval`] compiles eval
//!   code against the record of its caller's scopes, with its completion value
//!   and the part of EvalDeclarationInstantiation (§19.2.1.3) that is code;
//!   [`compile_dynamic_function`] compiles the function of
//!   CreateDynamicFunction (§20.2.1.1.1). Both are in `compile/eval.rs`, whose
//!   header says how the work is split with the VM's handler.
//!
//! # What it does not compile yet
//!
//! It returns [`CompileError::NotYetCompiled`] with a stated feature, never a
//! panic, for a construct it does not compile. After this slice there is none:
//! every source of the vendored Test262 subset compiles. Linking and evaluating
//! a module (ResolveExport, GetExportedNames, InitializeEnvironment, the
//! cyclic and asynchronous evaluation algorithms of §16.2.1.5†) are the
//! runtime's (7.8).
//!
//! # Known gaps in what it compiles
//!
//! - `super()` reads the active function's prototype when the op runs, after
//!   the arguments are evaluated, where §13.3.7.1† step 5 reads it before; the
//!   difference shows only if an argument expression changes that prototype.
//! - NamedEvaluation (§8.4.5†) covers a name known when the code is compiled:
//!   an identifier, an identifier or string key, a private name. A computed
//!   key, and a numeric key, name a function when `DefineMethod` and its
//!   siblings run or not at all.
//! - A member expression's computed key is converted when the access runs, as
//!   §13.3.3† (ES2024) has it; a computed property name of a literal, a class or
//!   a pattern is converted when it is evaluated, by
//!   [`crate::bytecode::Instr::ToPropertyKey`].
//! - A name that a `with` object or a direct eval's variable object may supply
//!   is resolved before the right side of an assignment to it, an update or a
//!   call (§13.15.2 step 1.a), but not for the target of a destructuring
//!   assignment or a `for` head, which look it up when they store.
//! - `import()` in eval code compiles to [`Instr::ImportCall`] as elsewhere,
//!   but the eval code's program belongs to no script or module of its own,
//!   which GetActiveScriptOrModule (§9.4.1†) would give as the referrer; the
//!   interpreter does not run that op yet.
//! - A named function expression's own name is a binding of its function's
//!   scope, so `var` of that name in sloppy eval code inside it assigns that
//!   (immutable) binding, where §19.2.1.3 step 18 makes a new variable of the
//!   function's varEnv.
//! - A labelled function declaration is compiled as a function declaration at
//!   its position, which is Annex B.3.2†'s reading; `if (x) l: function f() {}`
//!   does not parse.
//! - No differential against Boa yet.
//!
//! # Conventions of the output
//!
//! - **Registers.** Registers `0..nparams` are the arguments. A binding that is
//!   not captured has a register for as long as its scope is entered, then
//!   temporaries are allocated above, stack-wise.
//! - **The current environment** of a function is kept in registers: the
//!   function's `GetCalleeEnv` in its first register after the arguments, and
//!   one register for each scope of the function that creates an environment.
//!   Reaching a captured binding is `GetEnvParent` as many times as scopes that
//!   create an environment lie between, then `GetEnvSlot` or `SetEnvSlot`.
//! - **Temporal dead zone.** A `let` or `const` register or slot starts as the
//!   hole (§9.1.1.1.1 CreateMutableBinding, uninitialized) and a read or write
//!   before its declaration runs [`Instr::ThrowIfHole`]. The check is left out
//!   where the reference is in the same function as the declaration and after
//!   it in the source text (and the scope is not a `switch`'s), because then
//!   every path to it passes the initialization.
//! - **Loops** end in [`Instr::Loop`], the op that checks the termination flag.
//! - **`finally`** is compiled once. A completion that enters it (normal,
//!   throw, and each `break`, `continue` and `return` that leaves the `try`)
//!   stores a code in a register, and the block ends in a dispatch on it.
//! - **Source spans.** Every op is emitted with the span of the AST node it
//!   was compiled for.
//!
//! # Where the standard is followed
//!
//! Comments cite ECMA-262 (see `spec.rs` for the pinned edition). The third
//! slice adds §13.2.7.3 (regular expression literals), §15.5.2, §15.5.5 and
//! §27.5.3 (generators and `yield*`), §15.6, §15.8 and §27.6 to §27.7 (async
//! functions and async generators), §14.7.5.7 (`for await`), §14.11.2 (`with`),
//! §13.3.6.1, §19.2.1.1 and §19.2.1.3 (direct eval), §13.5.1.2 (`delete`),
//! §8.4.5 (NamedEvaluation) and §10.2.11 steps 27 and 28. The steps the second
//! slice implements: §14.15.3 (try-finally completion), §14.7.4.4
//! CreatePerIterationEnvironment, §14.12.4 (switch evaluation), §9.1.1.1.5
//! SetMutableBinding steps 3 to 6, §9.1.1.1.6 GetBindingValue step 2 (TDZ),
//! §15.2.5 InstantiateOrdinaryFunctionExpression, §10.2.11
//! FunctionDeclarationInstantiation, §13.15.5 and §14.3.3 (destructuring),
//! §14.7.5 (`for`-`in` and `for`-`of`), §15.7.14 ClassDefinitionEvaluation,
//! §13.2.8 (templates), §13.3.9 (optional chains), and Annex B.3.3.1. Section
//! numbers marked † are from memory (phase-7.md's convention). The fourth slice
//! adds §16.2 (modules: ParseModule §16.2.1.6.1†, InitializeEnvironment
//! §16.2.1.6.4†, §16.2.2 and §16.2.3 for import and export declarations),
//! §9.1.1.5† (module Environment Records), §13.3.10.1† (`import()`),
//! §13.3.12.1† (`import.meta`), §13.5.1.2† (`delete` of an optional chain) and
//! Annex B.3.4† (a function declaration as the body of an `if`).

use crate::bytecode::{
    Const, ErrorKind, EvalBinding, EvalName, EvalScope, EvalScopeInfo, EvalScopeKind, Flavor,
    FunctionCode, FunctionKind, GlobalDecls, Handler, Instr, LIMIT, Program, Reg, RegExpSite, Span,
    TemplateSite, VarScoped,
};
use crate::literal::{self, Number};
use crate::module::{self, ImportName, ModuleBinding, ModuleBindingInit, ModuleProgram};
use crate::scope::{self, Analysis, BKind, NONE, SKind, Target, span_of};
use clazel_js_syntax::ast::{Ast, Node, NodeKind, Op as AOp};
use std::collections::HashMap;

mod classes;
mod eval;
mod exports;
mod loops;
mod misc;
mod patterns;
mod suspend;

pub use eval::{EvalDecls, EvalProgram, compile_dynamic_function, compile_eval};

/// Why a script was not compiled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileError {
    /// The code uses a construct the compiler does not compile (see the module
    /// header; none is left in the vendored Test262 subset). Not a failure of the compiler: the construct is `feature`, at
    /// `span`.
    NotYetCompiled {
        /// The construct.
        feature: &'static str,
        /// Where it is.
        span: Span,
    },
    /// A function or a table is larger than the bytecode can hold (ops or
    /// registers beyond [`LIMIT`], more than `u32` constants and so on).
    TooLarge(&'static str),
    /// The AST was not what the parser guarantees, or the compiler has a bug.
    /// Never expected: the tests count these.
    Internal(&'static str),
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CompileError::NotYetCompiled { feature, span } => {
                write!(
                    f,
                    "not yet compiled: {feature} at {}..{}",
                    span.start, span.end
                )
            }
            CompileError::TooLarge(what) => write!(f, "too large: {what}"),
            CompileError::Internal(what) => write!(f, "internal error: {what}"),
        }
    }
}

impl std::error::Error for CompileError {}

type R<T> = Result<T, CompileError>;

/// Compiles a parsed script (`ast` was parsed from `src`, code points) to a
/// [`Program`].
///
/// Total: every AST has a result, and the compiler never panics. A script
/// with a construct that the module header lists as not compiled is a
/// [`CompileError::NotYetCompiled`]. An AST that is a module is
/// [`CompileError::Internal`]: [`compile_module`] compiles it.
pub fn compile_script(ast: &Ast, src: &[u32]) -> Result<Program, CompileError> {
    with_stack(ast, src, compile_inner)
}

/// Compiles a parsed module (`ast` was parsed from `src` with the module goal)
/// to a [`ModuleProgram`]: the code of its body and the static record that the
/// runtime links and evaluates (see [`crate::module`] for its shape).
///
/// Total, like [`compile_script`]. An AST that is a script is
/// [`CompileError::Internal`].
pub fn compile_module(ast: &Ast, src: &[u32]) -> Result<ModuleProgram, CompileError> {
    with_stack(ast, src, module_inner)
}

/// Runs `f` on a thread with a big stack when the AST is large.
fn with_stack<T: Send>(
    ast: &Ast,
    src: &[u32],
    f: impl Fn(&Ast, &[u32]) -> Result<T, CompileError> + Sync,
) -> Result<T, CompileError> {
    // Compilation recurses once per level of the AST (at most MAX_DEPTH of
    // them, each a few frames): a program that deep needs a bigger stack than
    // a test thread has, as the parser does.
    const SMALL: usize = 256;
    if ast.nodes.len() <= SMALL || clazel_js_syntax::exec::inline() {
        return f(ast, src);
    }
    clazel_js_syntax::exec::note_big_stack_thread();
    std::thread::scope(|s| {
        match std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn_scoped(s, || f(ast, src))
        {
            Ok(h) => h
                .join()
                .unwrap_or(Err(CompileError::Internal("the compiler thread panicked"))),
            Err(_) => f(ast, src),
        }
    })
}

fn eval_name_of(an: &Analysis) -> u32 {
    an.names
        .iter()
        .position(|n| n.iter().copied().eq("eval".chars().map(u32::from)))
        .and_then(|p| u32::try_from(p).ok())
        .unwrap_or(NONE)
}

fn compile_inner(ast: &Ast, src: &[u32]) -> Result<Program, CompileError> {
    let an = scope::analyze(ast, src)?;
    let root = ast.root;
    let rn = ast
        .nodes
        .get(root as usize)
        .ok_or(CompileError::Internal("no root"))?;
    if rn.kind != NodeKind::Script {
        return Err(CompileError::Internal(
            "compile_script was given a module: use compile_module",
        ));
    }
    let eval_name = eval_name_of(&an);
    let mut cg = Cg {
        ast,
        src,
        an: &an,
        out: Vec::new(),
        loc: vec![None; an.bindings.len()],
        eval_name,
        name_override: None,
        module_fns: Vec::new(),
        module_tla: false,
        f: FnState::new(FunctionKind::Script, false, Span { start: 0, end: 0 }, 0),
    };
    let main = cg.compile_function(root, FunctionKind::Script)?;
    let mut functions = Vec::with_capacity(cg.out.len());
    for f in cg.out {
        functions.push(f.ok_or(CompileError::Internal(
            "a function was reserved but not compiled",
        ))?);
    }
    Ok(Program { functions, main })
}

/// Whether the body of the module contains `await` or `for await` outside any
/// function (§16.2.1.6.1† step 7: HasTLA is ContainsAwait of the body, which
/// does not look inside functions).
fn module_has_tla(ast: &Ast, an: &Analysis) -> bool {
    ast.nodes.iter().enumerate().any(|(i, n)| {
        let awaits =
            n.kind == NodeKind::AwaitExpression || (n.kind == NodeKind::ForOfStatement && n.flag);
        awaits
            && an
                .owner_scope
                .get(i)
                .and_then(|&s| an.scopes.get(s as usize))
                .is_some_and(|sc| sc.func == 0)
    })
}

fn module_inner(ast: &Ast, src: &[u32]) -> Result<ModuleProgram, CompileError> {
    let an = scope::analyze(ast, src)?;
    let root = ast.root;
    let rn = ast
        .nodes
        .get(root as usize)
        .ok_or(CompileError::Internal("no root"))?;
    if rn.kind != NodeKind::Module {
        return Err(CompileError::Internal(
            "compile_module was given a script: use compile_script",
        ));
    }
    let ent = module::entries(ast, src)?;
    let has_tla = module_has_tla(ast, &an);
    let eval_name = eval_name_of(&an);
    let mut cg = Cg {
        ast,
        src,
        an: &an,
        out: Vec::new(),
        loc: vec![None; an.bindings.len()],
        eval_name,
        name_override: None,
        module_fns: Vec::new(),
        module_tla: has_tla,
        f: FnState::new(FunctionKind::Module, true, Span { start: 0, end: 0 }, 0),
    };
    let main = cg.compile_function(root, FunctionKind::Module)?;
    let module_fns = std::mem::take(&mut cg.module_fns);
    // The module environment's bindings (§16.2.1.6.4† InitializeEnvironment).
    let sc_id = an.own_scope.get(root as usize).copied().unwrap_or(NONE);
    let sc = cg.scope(sc_id)?;
    let mut bindings = Vec::new();
    for &b in &sc.bindings {
        let bd = cg.binding(b)?;
        // The compiler's own bindings (the module's `this` for its arrow
        // functions) have no name and are written by the body's first ops.
        if !matches!(
            bd.kind,
            BKind::Var | BKind::Let | BKind::Const | BKind::Import
        ) {
            continue;
        }
        let name = cg.name_units(bd.name)?;
        let entry = ent.imports.iter().position(|e| e.local_name == name);
        let init = match (entry, bd.kind) {
            (Some(e), _) => {
                let e32 = u32::try_from(e).map_err(|_| CompileError::TooLarge("imports"))?;
                match ent.imports.get(e).map(|x| &x.import_name) {
                    Some(ImportName::Namespace) => ModuleBindingInit::Namespace(e32),
                    _ => ModuleBindingInit::Import(e32),
                }
            }
            (None, BKind::Var) if bd.decl_fn != NONE => {
                let idx = module_fns
                    .iter()
                    .find(|(f, _)| *f == bd.decl_fn)
                    .map(|&(_, i)| i)
                    .ok_or(CompileError::Internal("a module function has no template"))?;
                ModuleBindingInit::Function(idx)
            }
            (None, BKind::Var) => ModuleBindingInit::Undefined,
            (None, _) => ModuleBindingInit::Uninitialized,
        };
        bindings.push(ModuleBinding {
            name,
            slot: bd.slot,
            init,
        });
    }
    let env_size = sc.env_size;
    let mut functions = Vec::with_capacity(cg.out.len());
    for f in cg.out {
        functions.push(f.ok_or(CompileError::Internal(
            "a function was reserved but not compiled",
        ))?);
    }
    Ok(ModuleProgram {
        program: Program { functions, main },
        requested_modules: ent.requested,
        import_entries: ent.imports,
        local_export_entries: ent.locals,
        indirect_export_entries: ent.indirects,
        star_export_entries: ent.stars,
        has_tla,
        env_size,
        bindings,
    })
}

/// How a `break` or `continue` reaches its target, and what a `return` does,
/// when it passes a `finally`.
#[derive(Clone, Copy, Debug)]
enum Exit {
    /// `break` to the control entry at this index.
    Break(usize),
    /// `continue` to the control entry at this index.
    Continue(usize),
    /// `return`, the value in a register.
    Return,
}

/// An entry of the control stack: what a `break`, a `continue` or a `return`
/// passes.
enum Ctl {
    Loop {
        labels: Vec<u32>,
        brk: usize,
        cont: usize,
        /// For a `for`-`of` loop: the iterator register, the label of the
        /// stub that rethrows (see [`Cg::emit_iter_close`]), and whether the
        /// loop is a `for await`, whose close awaits.
        close: Option<(Reg, usize, bool)>,
    },
    Switch {
        labels: Vec<u32>,
        brk: usize,
    },
    Labelled {
        labels: Vec<u32>,
        brk: usize,
    },
    Finally {
        fin: usize,
        ctype: Reg,
        cvalue: Reg,
        pending: Vec<Exit>,
    },
}

/// The state of the function being compiled.
struct FnState {
    kind: FunctionKind,
    /// Whether the function is a generator, an async function or both.
    flavor: Flavor,
    strict: bool,
    span: Span,
    instrs: Vec<Instr>,
    spans: Vec<Span>,
    consts: Vec<Const>,
    const_map: HashMap<Const, u32>,
    nics: u32,
    next_reg: Reg,
    max_reg: Reg,
    /// Label to op index, once bound.
    labels: Vec<Option<u32>>,
    /// Exception-table entries, by label.
    handlers: Vec<(usize, usize, usize)>,
    ctl: Vec<Ctl>,
    cur_scope: u32,
    /// The register holding the function's callee environment.
    base_env: Reg,
    /// The register holding the environment of each entered scope that creates one.
    env_regs: HashMap<u32, Reg>,
    /// The register watermark at each entered scope.
    scope_marks: Vec<Reg>,
    /// The number of parameters (registers `0..nparams` hold the arguments).
    nparams: u32,
    /// The function's own scope.
    fscope: u32,
    /// The parameter list is a simple one (plain identifiers).
    simple_params: bool,
    /// For eval code's main function: the register holding the completion
    /// value of the statements run so far (see `Cg::stmt`).
    completion: Option<Reg>,
}

impl FnState {
    fn new(kind: FunctionKind, strict: bool, span: Span, nparams: u32) -> Self {
        FnState {
            kind,
            flavor: Flavor::Plain,
            strict,
            span,
            instrs: Vec::new(),
            spans: Vec::new(),
            consts: Vec::new(),
            const_map: HashMap::new(),
            nics: 0,
            next_reg: nparams,
            max_reg: nparams,
            labels: Vec::new(),
            handlers: Vec::new(),
            ctl: Vec::new(),
            cur_scope: NONE,
            base_env: 0,
            env_regs: HashMap::new(),
            scope_marks: Vec::new(),
            nparams,
            fscope: NONE,
            simple_params: true,
            completion: None,
        }
    }
}

/// The facts about a function that its code generation does not produce.
struct FnMeta {
    name: Vec<u16>,
    kind: FunctionKind,
    flavor: Flavor,
    nparams: u32,
    length: u32,
    span: Span,
}

/// The code generator.
struct Cg<'a> {
    ast: &'a Ast,
    src: &'a [u32],
    an: &'a Analysis,
    out: Vec<Option<FunctionCode>>,
    /// The register of each binding that is not captured, once its scope is entered.
    loc: Vec<Option<Reg>>,
    /// The interned name `eval`, or [`NONE`].
    eval_name: u32,
    /// The name the next compiled function gets instead of its own (a class
    /// constructor is named for its class).
    name_override: Option<Vec<u16>>,
    /// For a module: each hoisted function declaration (node) with the index of
    /// its template, which the module record lists (see [`crate::module`]).
    module_fns: Vec<(u32, u32)>,
    /// The module body has top-level `await`: it is an async function body.
    module_tla: bool,
    f: FnState,
}

/// Whether compiling the kind writes its destination register only with its
/// last op, after every operand has been read. Only these may be compiled
/// straight into a binding's register: for any other kind the destination
/// could be overwritten before an operand that reads it is evaluated.
fn final_op_kind(k: NodeKind) -> bool {
    matches!(
        k,
        NodeKind::NumericLiteral
            | NodeKind::StringLiteral
            | NodeKind::NullLiteral
            | NodeKind::RegularExpressionLiteral
            | NodeKind::BooleanLiteral
            | NodeKind::ThisExpression
            | NodeKind::IdentifierReference
            | NodeKind::NewTarget
            | NodeKind::FunctionExpression
            | NodeKind::GeneratorExpression
            | NodeKind::AsyncFunctionExpression
            | NodeKind::AsyncGeneratorExpression
            | NodeKind::ArrowFunction
            | NodeKind::AsyncArrowFunction
            | NodeKind::MemberExpression
            | NodeKind::CallExpression
            | NodeKind::NewExpression
            | NodeKind::UnaryExpression
            | NodeKind::ExponentiationExpression
            | NodeKind::MultiplicativeExpression
            | NodeKind::AdditiveExpression
            | NodeKind::ShiftExpression
            | NodeKind::RelationalExpression
            | NodeKind::EqualityExpression
            | NodeKind::BitwiseANDExpression
            | NodeKind::BitwiseXORExpression
            | NodeKind::BitwiseORExpression
    )
}

/// The op for a binary operator (§13.6 to §13.12), or of a compound
/// assignment (§13.15.2), writing `dst`.
fn binary_instr(kind: NodeKind, op: AOp, dst: Reg, a: Reg, b: Reg) -> Option<Instr> {
    Some(match (kind, op) {
        (NodeKind::ExponentiationExpression, _) | (_, AOp::ExpAssign) => Instr::Exp { dst, a, b },
        (NodeKind::MultiplicativeExpression, AOp::Mul) | (_, AOp::MulAssign) => {
            Instr::Mul { dst, a, b }
        }
        (NodeKind::MultiplicativeExpression, AOp::Div) | (_, AOp::DivAssign) => {
            Instr::Div { dst, a, b }
        }
        (NodeKind::MultiplicativeExpression, AOp::Rem) | (_, AOp::RemAssign) => {
            Instr::Mod { dst, a, b }
        }
        (NodeKind::AdditiveExpression, AOp::Add) | (_, AOp::AddAssign) => Instr::Add { dst, a, b },
        (NodeKind::AdditiveExpression, AOp::Sub) | (_, AOp::SubAssign) => Instr::Sub { dst, a, b },
        (NodeKind::ShiftExpression, AOp::Shl) | (_, AOp::ShlAssign) => Instr::Shl { dst, a, b },
        (NodeKind::ShiftExpression, AOp::Shr) | (_, AOp::ShrAssign) => Instr::Shr { dst, a, b },
        (NodeKind::ShiftExpression, AOp::UShr) | (_, AOp::UShrAssign) => Instr::UShr { dst, a, b },
        (NodeKind::RelationalExpression, AOp::Lt) => Instr::Lt { dst, a, b },
        (NodeKind::RelationalExpression, AOp::Gt) => Instr::Gt { dst, a, b },
        (NodeKind::RelationalExpression, AOp::Le) => Instr::Le { dst, a, b },
        (NodeKind::RelationalExpression, AOp::Ge) => Instr::Ge { dst, a, b },
        (NodeKind::RelationalExpression, AOp::InstanceOf) => Instr::InstanceOf { dst, a, b },
        (NodeKind::RelationalExpression, AOp::In) => Instr::HasProperty { dst, a, b },
        (NodeKind::EqualityExpression, AOp::Eq) => Instr::LooseEq { dst, a, b },
        (NodeKind::EqualityExpression, AOp::Ne) => Instr::LooseNe { dst, a, b },
        (NodeKind::EqualityExpression, AOp::StrictEq) => Instr::StrictEq { dst, a, b },
        (NodeKind::EqualityExpression, AOp::StrictNe) => Instr::StrictNe { dst, a, b },
        (NodeKind::BitwiseANDExpression, _) | (_, AOp::BitAndAssign) => Instr::BitAnd { dst, a, b },
        (NodeKind::BitwiseXORExpression, _) | (_, AOp::BitXorAssign) => Instr::BitXor { dst, a, b },
        (NodeKind::BitwiseORExpression, _) | (_, AOp::BitOrAssign) => Instr::BitOr { dst, a, b },
        _ => return None,
    })
}

/// A member access's property, by its kind.
enum Prop {
    /// `.name`: the constant-pool index of the name.
    Named(u32),
    /// `[expr]`: the register holding the key.
    Computed(Reg),
    /// `.#name`: the register holding the Private Name.
    Private(Reg),
    /// `super.name` or `super[expr]`: the registers of the super base, the key
    /// and the receiver (`this`).
    Super { base: Reg, key: Reg, this: Reg },
}

impl<'a> Cg<'a> {
    // ------------------------------------------------------------------
    // Small helpers
    // ------------------------------------------------------------------

    fn node(&self, n: u32) -> R<&'a Node> {
        let ast: &'a Ast = self.ast;
        ast.nodes
            .get(n as usize)
            .ok_or(CompileError::Internal("node index out of range"))
    }

    fn child(&self, nd: &Node, i: usize) -> R<u32> {
        nd.children
            .get(i)
            .copied()
            .ok_or(CompileError::Internal("missing child"))
    }

    fn sp(&self, n: u32) -> Span {
        span_of(self.ast, n as usize)
    }

    fn not_yet<T>(&self, feature: &'static str, n: u32) -> R<T> {
        Err(CompileError::NotYetCompiled {
            feature,
            span: self.sp(n),
        })
    }

    fn emit(&mut self, i: Instr, sp: Span) -> R<()> {
        if self.f.instrs.len() >= (LIMIT as usize).saturating_sub(2) {
            return Err(CompileError::TooLarge("ops in a function"));
        }
        self.f.instrs.push(i);
        self.f.spans.push(sp);
        Ok(())
    }

    fn alloc(&mut self) -> R<Reg> {
        self.alloc_n(1)
    }

    fn alloc_n(&mut self, n: u32) -> R<Reg> {
        let r = self.f.next_reg;
        let end = r
            .checked_add(n)
            .ok_or(CompileError::TooLarge("registers"))?;
        if end >= LIMIT.saturating_sub(2) {
            return Err(CompileError::TooLarge("registers"));
        }
        self.f.next_reg = end;
        if end > self.f.max_reg {
            self.f.max_reg = end;
        }
        Ok(r)
    }

    fn mark(&self) -> Reg {
        self.f.next_reg
    }

    fn release(&mut self, m: Reg) {
        self.f.next_reg = m;
    }

    fn konst(&mut self, c: Const) -> R<u32> {
        if let Some(&k) = self.f.const_map.get(&c) {
            return Ok(k);
        }
        let k =
            u32::try_from(self.f.consts.len()).map_err(|_| CompileError::TooLarge("constants"))?;
        self.f.consts.push(c.clone());
        self.f.const_map.insert(c, k);
        Ok(k)
    }

    fn str_const(&mut self, s: &str) -> R<u32> {
        self.konst(Const::String(s.encode_utf16().collect()))
    }

    fn ic(&mut self) -> u32 {
        let i = self.f.nics;
        self.f.nics = i.saturating_add(1);
        i
    }

    fn label(&mut self) -> usize {
        self.f.labels.push(None);
        self.f.labels.len().saturating_sub(1)
    }

    fn bind(&mut self, l: usize) -> R<()> {
        let here = u32::try_from(self.f.instrs.len()).map_err(|_| CompileError::TooLarge("ops"))?;
        let slot = self
            .f
            .labels
            .get_mut(l)
            .ok_or(CompileError::Internal("no such label"))?;
        *slot = Some(here);
        Ok(())
    }

    fn is_bound(&self, l: usize) -> bool {
        matches!(self.f.labels.get(l), Some(Some(_)))
    }

    fn label_id(l: usize) -> R<u32> {
        u32::try_from(l).map_err(|_| CompileError::TooLarge("labels"))
    }

    /// A jump to `l`: a back-edge ([`Instr::Loop`]) when `l` is already bound.
    fn jump(&mut self, l: usize, sp: Span) -> R<()> {
        let target = Self::label_id(l)?;
        if self.is_bound(l) {
            self.emit(Instr::Loop { target }, sp)
        } else {
            self.emit(Instr::Jump { target }, sp)
        }
    }

    fn jump_if_false(&mut self, cond: Reg, l: usize, sp: Span) -> R<()> {
        let target = Self::label_id(l)?;
        self.emit(Instr::JumpIfFalse { cond, target }, sp)
    }

    fn jump_if_true(&mut self, cond: Reg, l: usize, sp: Span) -> R<()> {
        let target = Self::label_id(l)?;
        self.emit(Instr::JumpIfTrue { cond, target }, sp)
    }

    fn load_int(&mut self, dst: Reg, v: i32, sp: Span) -> R<()> {
        self.emit(Instr::LoadInt { dst, imm: v }, sp)
    }

    fn name_units(&self, name: u32) -> R<Vec<u16>> {
        let cps = self
            .an
            .names
            .get(name as usize)
            .ok_or(CompileError::Internal("no such name"))?;
        Ok(literal::to_utf16(cps))
    }

    fn name_of(&self, n: u32) -> u32 {
        self.an.name_of.get(n as usize).copied().unwrap_or(NONE)
    }

    fn res(&self, n: u32) -> u32 {
        self.an.res.get(n as usize).copied().unwrap_or(NONE)
    }

    /// `n` with parentheses removed (§13.2.9: a parenthesized reference is the
    /// same reference).
    fn unparen(&self, mut n: u32) -> R<u32> {
        loop {
            let nd = self.node(n)?;
            if nd.kind == NodeKind::ParenthesizedExpression {
                n = self.child(nd, 0)?;
            } else {
                return Ok(n);
            }
        }
    }

    // ------------------------------------------------------------------
    // Environments and bindings
    // ------------------------------------------------------------------

    fn scope(&self, s: u32) -> R<&'a scope::Scope> {
        let an: &'a Analysis = self.an;
        an.scopes
            .get(s as usize)
            .ok_or(CompileError::Internal("no such scope"))
    }

    fn binding(&self, b: u32) -> R<&'a scope::Binding> {
        let an: &'a Analysis = self.an;
        an.bindings
            .get(b as usize)
            .ok_or(CompileError::Internal("no such binding"))
    }

    fn cur_func_index(&self) -> R<u32> {
        Ok(self.scope(self.f.cur_scope)?.func)
    }

    /// The register holding the environment of the innermost scope at or
    /// above the current one that creates one (the current environment), or
    /// the function's callee environment if there is none in this function.
    fn current_env_reg(&self) -> R<Reg> {
        let func = self.cur_func_index()?;
        let mut s = self.f.cur_scope;
        while s != NONE {
            let sc = self.scope(s)?;
            if sc.has_env() {
                if sc.func == func {
                    return self
                        .f
                        .env_regs
                        .get(&s)
                        .copied()
                        .ok_or(CompileError::Internal("scope has no environment register"));
                }
                return Ok(self.f.base_env);
            }
            s = sc.parent;
        }
        Ok(self.f.base_env)
    }

    /// A register holding the environment object that has binding `b`'s slot.
    /// Emits `GetEnvParent` into a fresh temporary for each scope that creates
    /// an environment between the current scope and `b`'s (§9.1.2.1
    /// GetIdentifierReference step 3: the outer environment). The caller
    /// releases the temporary with `mark`/`release`.
    fn env_for(&mut self, b: u32, sp: Span) -> R<Reg> {
        let target = self.binding(b)?.scope;
        self.env_for_scope(target, sp)
    }

    /// As [`Self::env_for`], for the environment object of scope `target`.
    fn env_for_scope(&mut self, target: u32, sp: Span) -> R<Reg> {
        let func = self.cur_func_index()?;
        let mut s = self.f.cur_scope;
        let mut hops: u32 = 0;
        let mut start: Option<Reg> = None;
        loop {
            if s == NONE {
                return Err(CompileError::Internal("binding's scope is not an ancestor"));
            }
            let sc = self.scope(s)?;
            if sc.has_env() {
                if start.is_none() {
                    start = Some(if sc.func == func {
                        self.f
                            .env_regs
                            .get(&s)
                            .copied()
                            .ok_or(CompileError::Internal("scope has no environment register"))?
                    } else {
                        self.f.base_env
                    });
                }
                if s != target {
                    hops = hops.saturating_add(1);
                }
            }
            if s == target {
                break;
            }
            s = sc.parent;
        }
        let mut reg = start.ok_or(CompileError::Internal(
            "captured binding in a scope without an environment",
        ))?;
        if hops > 0 {
            let t = self.alloc()?;
            let mut from = reg;
            for _ in 0..hops {
                self.emit(Instr::GetEnvParent { dst: t, env: from }, sp)?;
                from = t;
            }
            reg = t;
        }
        Ok(reg)
    }

    /// The register of a binding that is not captured.
    fn reg_of(&self, b: u32) -> R<Reg> {
        self.loc
            .get(b as usize)
            .copied()
            .flatten()
            .ok_or(CompileError::Internal("binding has no register"))
    }

    /// Whether a reference at `refpos` to the `let` or `const` binding `b`
    /// needs the TDZ check (module header).
    fn needs_tdz(&self, b: u32, refpos: usize) -> R<bool> {
        let bd = self.binding(b)?;
        if !matches!(bd.kind, BKind::Let | BKind::Const) || bd.decl_fn != NONE {
            return Ok(false);
        }
        let same_fn = self.cur_func_index()? == self.scope(bd.scope)?.func;
        let in_switch = self.scope(bd.scope)?.kind == SKind::Switch;
        Ok(!(same_fn && refpos >= bd.init_end && !in_switch))
    }

    /// A binding that a read or a write needs no check or environment for.
    fn simple_local(&self, n: u32) -> R<Option<Reg>> {
        let b = self.res(n);
        if b == NONE {
            return Ok(None);
        }
        let bd = self.binding(b)?;
        if bd.captured
            || !self.dyn_scopes(bd.scope)?.is_empty()
            || matches!(
                bd.kind,
                BKind::Const
                    | BKind::FuncName
                    | BKind::This
                    | BKind::DerivedThis
                    | BKind::NewTarget
                    | BKind::Callee
                    | BKind::PrivateName
                    | BKind::Hidden
            )
        {
            return Ok(None);
        }
        let start = self.node(n)?.start;
        if self.needs_tdz(b, start)? {
            return Ok(None);
        }
        Ok(Some(self.reg_of(b)?))
    }

    /// `dst := value of binding b`, referenced at `refpos`.
    fn read_binding(&mut self, b: u32, refpos: usize, dst: Reg, sp: Span) -> R<()> {
        let bd = self.binding(b)?;
        if bd.kind == BKind::Import {
            // §9.1.1.5.1† GetBindingValue of an indirect binding.
            let m = self.mark();
            let env = self.env_for(b, sp)?;
            self.emit(
                Instr::GetImportBinding {
                    dst,
                    env,
                    idx: bd.slot,
                },
                sp,
            )?;
            self.release(m);
            return Ok(());
        }
        let tdz = self.needs_tdz(b, refpos)?;
        if bd.captured {
            let m = self.mark();
            let env = self.env_for(b, sp)?;
            self.emit(
                Instr::GetEnvSlot {
                    dst,
                    env,
                    idx: bd.slot,
                },
                sp,
            )?;
            self.release(m);
            if tdz {
                // §9.1.1.1.6 step 2: an uninitialized binding is a ReferenceError.
                self.emit(Instr::ThrowIfHole { src: dst }, sp)?;
            }
        } else {
            let r = self.reg_of(b)?;
            if tdz {
                self.emit(Instr::ThrowIfHole { src: r }, sp)?;
            }
            if r != dst {
                self.emit(Instr::Move { dst, src: r }, sp)?;
            }
        }
        Ok(())
    }

    /// Initializes binding `b` (a declaration's initialization: no TDZ check,
    /// and the `const` rule does not apply).
    fn init_binding(&mut self, b: u32, src: Reg, sp: Span) -> R<()> {
        let bd = self.binding(b)?;
        if bd.captured {
            let m = self.mark();
            let env = self.env_for(b, sp)?;
            self.emit(
                Instr::SetEnvSlot {
                    env,
                    idx: bd.slot,
                    src,
                },
                sp,
            )?;
            self.release(m);
        } else {
            let r = self.reg_of(b)?;
            if r != src {
                self.emit(Instr::Move { dst: r, src }, sp)?;
            }
        }
        Ok(())
    }

    fn throw_error(&mut self, kind: ErrorKind, msg: &str, sp: Span) -> R<()> {
        let k = self.str_const(msg)?;
        self.emit(Instr::ThrowError { kind, msg: k }, sp)
    }

    /// Assigns `src` to binding `b`, referenced at `refpos`:
    /// §9.1.1.1.5 SetMutableBinding (step 3 TDZ; step 5 the immutable case)
    /// and §15.2.5 for a function expression's own name.
    fn write_binding(&mut self, b: u32, src: Reg, refpos: usize, sp: Span) -> R<()> {
        let bd = self.binding(b)?;
        let tdz = self.needs_tdz(b, refpos)?;
        match bd.kind {
            // An import binding is immutable (§9.1.1.5.5† CreateImportBinding).
            BKind::Const | BKind::Import => {
                if tdz {
                    self.check_hole(b, sp)?;
                }
                self.throw_error(ErrorKind::TypeError, "Assignment to constant variable.", sp)
            }
            BKind::FuncName => {
                if self.f.strict {
                    self.throw_error(ErrorKind::TypeError, "Assignment to constant variable.", sp)
                } else {
                    Ok(())
                }
            }
            _ => {
                if tdz {
                    self.check_hole(b, sp)?;
                }
                self.init_binding(b, src, sp)
            }
        }
    }

    /// Initializes the binding that declaration target `n` (a `BindingIdentifier`)
    /// names: a scope's binding, or, for a top-level `let`, `const` or `class`
    /// of a script, the global declarative record's
    /// ([`Instr::InitGlobalLexical`]).
    pub(super) fn init_ident(&mut self, n: u32, src: Reg, sp: Span) -> R<()> {
        let b = self.res(n);
        if b != NONE {
            return self.init_binding(b, src, sp);
        }
        let name = self.name_of(n);
        let key = self.konst(Const::String(self.name_units(name)?))?;
        self.emit(Instr::InitGlobalLexical { key, src }, sp)
    }

    /// Throws if binding `b` currently holds the hole.
    fn check_hole(&mut self, b: u32, sp: Span) -> R<()> {
        let bd = self.binding(b)?;
        if bd.captured {
            let m = self.mark();
            let t = self.alloc()?;
            let env = self.env_for(b, sp)?;
            self.emit(
                Instr::GetEnvSlot {
                    dst: t,
                    env,
                    idx: bd.slot,
                },
                sp,
            )?;
            self.emit(Instr::ThrowIfHole { src: t }, sp)?;
            self.release(m);
        } else {
            let r = self.reg_of(b)?;
            self.emit(Instr::ThrowIfHole { src: r }, sp)?;
        }
        Ok(())
    }

    /// The scopes between the current one and `target` (a binding's scope, or
    /// [`NONE`] for a global) whose object a reference to a name that none of
    /// the scopes in between binds must consult first, innermost first, each with
    /// whether it is a `with` statement's (§9.1.2.1 GetIdentifierReference step 1:
    /// the environment's HasBinding comes before the outer environment's). A
    /// `with` body is one; the function scope of sloppy code that calls direct eval
    /// is another (its variable object, §19.2.1.3†), but only for a reference
    /// that leaves the function: its own bindings cannot be shadowed by what eval
    /// declares.
    fn dyn_scopes(&self, target: u32) -> R<Vec<(u32, bool)>> {
        let mut out = Vec::new();
        let mut s = self.f.cur_scope;
        while s != NONE && s != target {
            let sc = self.scope(s)?;
            match sc.kind {
                SKind::With => out.push((s, true)),
                SKind::Function | SKind::Body if self.an.dyn_binding.contains_key(&s) => {
                    out.push((s, false));
                }
                _ => {}
            }
            s = sc.parent;
        }
        Ok(out)
    }

    /// The dynamic scopes of the identifier reference `n`.
    fn ident_dyn(&self, n: u32) -> R<Vec<(u32, bool)>> {
        let b = self.res(n);
        let target = if b == NONE {
            NONE
        } else {
            self.binding(b)?.scope
        };
        self.dyn_scopes(target)
    }

    /// ResolveBinding of the identifier reference `n` when a dynamic scope lies
    /// in front of its static resolution (§9.1.2.1 step 1: "If env.HasBinding(name)
    /// is true, return the Reference Record"): tests each such scope's object
    /// with [`Instr::WithHas`], innermost first, and leaves the first that has
    /// the name in the returned register, `undefined` when none does. When
    /// `this` is wanted (a call, §13.3.6.2† EvaluateCall: the reference's
    /// WithBaseObject §9.1.1.2.11†), it is that object for a `with` scope and
    /// `undefined` otherwise. `None` if no dynamic scope applies.
    fn resolve_dyn(&mut self, n: u32, this: Option<Reg>) -> R<Option<Reg>> {
        let dyns = self.ident_dyn(n)?;
        if dyns.is_empty() {
            return Ok(None);
        }
        let sp = self.sp(n);
        let name = self.name_of(n);
        let key = self.konst(Const::String(self.name_units(name)?))?;
        let holder = self.alloc()?;
        self.emit(Instr::LoadUndefined { dst: holder }, sp)?;
        if let Some(t) = this {
            self.emit(Instr::LoadUndefined { dst: t }, sp)?;
        }
        let done = self.label();
        for (s, is_with) in dyns {
            let m = self.mark();
            let (obj, found) = (self.alloc()?, self.alloc()?);
            let slot = self.dyn_slot(s)?;
            let env = self.env_for_scope(s, sp)?;
            self.emit(
                Instr::GetEnvSlot {
                    dst: obj,
                    env,
                    idx: slot,
                },
                sp,
            )?;
            self.emit(
                Instr::WithHas {
                    dst: found,
                    obj,
                    key,
                },
                sp,
            )?;
            let next = self.label();
            self.jump_if_false(found, next, sp)?;
            self.emit(
                Instr::Move {
                    dst: holder,
                    src: obj,
                },
                sp,
            )?;
            if let (Some(t), true) = (this, is_with) {
                self.emit(Instr::Move { dst: t, src: obj }, sp)?;
            }
            self.jump(done, sp)?;
            self.bind(next)?;
            self.release(m);
        }
        self.bind(done)?;
        Ok(Some(holder))
    }

    /// The slot of scope `s`'s environment object that holds its binding object.
    fn dyn_slot(&self, s: u32) -> R<u32> {
        let b = self
            .an
            .dyn_binding
            .get(&s)
            .copied()
            .ok_or(CompileError::Internal("scope without a binding object"))?;
        Ok(self.binding(b)?.slot)
    }

    /// `dst := the identifier reference n`: a binding, or a global
    /// (§9.1.2.1 GetIdentifierReference, GetValue §6.2.5.5).
    fn read_ident(&mut self, n: u32, dst: Reg) -> R<()> {
        let m = self.mark();
        let h = self.resolve_dyn(n, None)?;
        self.read_ident_h(n, dst, h)?;
        self.release(m);
        Ok(())
    }

    /// As [`Self::read_ident`], for a reference resolved by
    /// [`Self::resolve_dyn`] to `holder` (GetBindingValue §9.1.1.2.6†).
    fn read_ident_h(&mut self, n: u32, dst: Reg, holder: Option<Reg>) -> R<()> {
        let sp = self.sp(n);
        let Some(h) = holder else {
            return self.read_ident_static(n, dst);
        };
        let (st, end) = (self.label(), self.label());
        let name = self.name_of(n);
        let key = self.konst(Const::String(self.name_units(name)?))?;
        let target = Self::label_id(st)?;
        self.emit(Instr::JumpIfUndefined { src: h, target }, sp)?;
        self.emit(
            Instr::WithGet {
                dst,
                obj: h,
                key,
                strict: self.f.strict,
            },
            sp,
        )?;
        self.jump(end, sp)?;
        self.bind(st)?;
        self.read_ident_static(n, dst)?;
        self.bind(end)
    }

    fn read_ident_static(&mut self, n: u32, dst: Reg) -> R<()> {
        let sp = self.sp(n);
        let b = self.res(n);
        if b == NONE {
            let name = self.name_of(n);
            let key = self.konst(Const::String(self.name_units(name)?))?;
            let ic = self.ic();
            self.emit(Instr::GetGlobal { dst, key, ic }, sp)
        } else {
            let start = self.node(n)?.start;
            self.read_binding(b, start, dst, sp)
        }
    }

    /// Assigns `src` to the identifier reference `n` (PutValue §6.2.5.6).
    fn write_ident(&mut self, n: u32, src: Reg) -> R<()> {
        let m = self.mark();
        let h = self.resolve_dyn(n, None)?;
        self.write_ident_h(n, src, h)?;
        self.release(m);
        Ok(())
    }

    /// As [`Self::write_ident`], for a reference resolved by
    /// [`Self::resolve_dyn`] to `holder` (SetMutableBinding §9.1.1.2.5†).
    fn write_ident_h(&mut self, n: u32, src: Reg, holder: Option<Reg>) -> R<()> {
        let sp = self.sp(n);
        let Some(h) = holder else {
            return self.write_ident_static(n, src);
        };
        let (st, end) = (self.label(), self.label());
        let name = self.name_of(n);
        let key = self.konst(Const::String(self.name_units(name)?))?;
        let target = Self::label_id(st)?;
        self.emit(Instr::JumpIfUndefined { src: h, target }, sp)?;
        self.emit(
            Instr::WithSet {
                obj: h,
                key,
                val: src,
                strict: self.f.strict,
            },
            sp,
        )?;
        self.jump(end, sp)?;
        self.bind(st)?;
        self.write_ident_static(n, src)?;
        self.bind(end)
    }

    fn write_ident_static(&mut self, n: u32, src: Reg) -> R<()> {
        let sp = self.sp(n);
        let b = self.res(n);
        if b == NONE {
            let name = self.name_of(n);
            let key = self.konst(Const::String(self.name_units(name)?))?;
            let ic = self.ic();
            self.emit(Instr::SetGlobal { key, src, ic }, sp)
        } else {
            let start = self.node(n)?.start;
            self.write_binding(b, src, start, sp)
        }
    }

    // ------------------------------------------------------------------
    // Scopes
    // ------------------------------------------------------------------

    /// Enters scope `s`: gives its bindings registers or slots, creates its
    /// environment object if it has one, and initializes its bindings:
    /// parameters into captured slots, `var`s to `undefined`, `let` and `const`
    /// to the hole, and hoisted functions (§10.2.11 steps 27 to 36,
    /// §14.2.3 BlockDeclarationInstantiation, §16.1.7).
    fn enter_scope(&mut self, s: u32, sp: Span) -> R<()> {
        let sc = self.scope(s)?;
        let mark = self.mark();
        self.f.scope_marks.push(mark);
        for &b in &sc.bindings {
            let bd = self.binding(b)?;
            if bd.captured {
                continue;
            }
            let r = if sc.kind == SKind::Function && bd.param != NONE {
                bd.param
            } else {
                self.alloc()?
            };
            if let Some(slot) = self.loc.get_mut(b as usize) {
                *slot = Some(r);
            }
        }
        if sc.kind == SKind::Module {
            // The runtime created the module environment when it linked the
            // module (§16.2.1.6.4†), and the body runs in it: it is the callee
            // environment.
            if sc.has_env() {
                self.f.env_regs.insert(s, self.f.base_env);
            }
        } else if sc.has_env() {
            let parent = if matches!(sc.kind, SKind::Function | SKind::Script) {
                self.f.base_env
            } else {
                self.current_env_reg()?
            };
            let r = self.alloc()?;
            self.emit(
                Instr::NewEnv {
                    dst: r,
                    parent,
                    size: sc.env_size,
                },
                sp,
            )?;
            self.f.env_regs.insert(s, r);
        }
        self.f.cur_scope = s;
        for &b in &sc.bindings {
            let bd = self.binding(b)?;
            // A module's declarations were initialized when it was linked.
            if sc.kind == SKind::Module
                && matches!(
                    bd.kind,
                    BKind::Var | BKind::Let | BKind::Const | BKind::Import
                )
            {
                continue;
            }
            match bd.kind {
                BKind::Import => {}
                BKind::Var => {
                    if bd.param != NONE {
                        if bd.captured {
                            self.init_binding(b, bd.param, sp)?;
                        }
                    } else if bd.decl_fn == NONE {
                        let m = self.mark();
                        let t = self.alloc()?;
                        // §10.2.11† step 28.f.i: in a body scope, a `var` that is
                        // also a parameter (or `arguments`) starts with that
                        // binding's value, any other `var` with `undefined`.
                        let param = if sc.kind == SKind::Body {
                            self.scope(self.f.fscope)?.names.get(&bd.name).copied()
                        } else {
                            None
                        };
                        match param {
                            Some(pb) => self.read_binding(pb, usize::MAX, t, sp)?,
                            None => self.emit(Instr::LoadUndefined { dst: t }, sp)?,
                        }
                        self.init_binding(b, t, sp)?;
                        self.release(m);
                    }
                }
                BKind::Let | BKind::Const => {
                    if bd.decl_fn == NONE && !bd.captured {
                        let r = self.reg_of(b)?;
                        self.emit(Instr::LoadHole { dst: r }, sp)?;
                    }
                }
                BKind::Catch => {}
                BKind::FuncName => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    self.emit(Instr::GetCallee { dst: t }, sp)?;
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::This => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    self.emit(Instr::GetThis { dst: t }, sp)?;
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::DerivedThis => {
                    // The hole until `super()` returns (§9.1.1.3.1† BindThisValue);
                    // a captured binding's slot is a hole already.
                    if !bd.captured {
                        let r = self.reg_of(b)?;
                        self.emit(Instr::LoadHole { dst: r }, sp)?;
                    }
                }
                BKind::NewTarget => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    self.emit(Instr::GetNewTarget { dst: t }, sp)?;
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::Callee => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    self.emit(Instr::GetCallee { dst: t }, sp)?;
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::Arguments => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    if !sc.strict && self.f.simple_params {
                        // §10.4.4.7†: the parameters live in the environment
                        // object, and the map says which slot each one has.
                        let mut map: Vec<Option<u32>> = vec![None; self.f.nparams as usize];
                        for &pb in &sc.bindings {
                            let pd = self.binding(pb)?;
                            if pd.param != NONE
                                && let Some(e) = map.get_mut(pd.param as usize)
                            {
                                *e = Some(pd.slot);
                            }
                        }
                        let k = self.konst(Const::ArgumentsMap(map))?;
                        // With no parameter there is no environment object, and
                        // the map is empty: the callee's own environment stands in.
                        let env = self.f.env_regs.get(&s).copied().unwrap_or(self.f.base_env);
                        self.emit(Instr::CreateMappedArguments { dst: t, env, k }, sp)?;
                    } else {
                        self.emit(Instr::CreateUnmappedArguments { dst: t }, sp)?;
                    }
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::PrivateName => {
                    let m = self.mark();
                    let t = self.alloc()?;
                    let desc = self.name_units(bd.name)?;
                    let k = self.konst(Const::String(desc))?;
                    self.emit(Instr::NewPrivateName { dst: t, k }, sp)?;
                    self.init_binding(b, t, sp)?;
                    self.release(m);
                }
                BKind::Hidden => {}
                // Set by the `with` statement, once its object is known.
                BKind::WithObject => {}
                BKind::EvalVars => {
                    // The variable object of sloppy eval code's declarations:
                    // an ordinary object without a prototype, so that
                    // WithHas finds only what eval declared and no
                    // @@unscopables.
                    let m = self.mark();
                    let (o, nul) = (self.alloc()?, self.alloc()?);
                    self.emit(Instr::NewObject { dst: o }, sp)?;
                    self.emit(Instr::LoadNull { dst: nul }, sp)?;
                    self.emit(Instr::SetLiteralProto { obj: o, val: nul }, sp)?;
                    self.init_binding(b, o, sp)?;
                    self.release(m);
                }
            }
        }
        // Hoisted function declarations, in source order.
        for &fnode in &sc.funcs {
            let fnn = self.node(fnode)?;
            let name_node = self.child(fnn, 0)?;
            let name = self.name_of(name_node);
            let m = self.mark();
            // A script's functions were created by `DeclareGlobals` (§16.1.7†
            // step 16), before this prologue.
            if !matches!(sc.kind, SKind::Script | SKind::Module)
                && let Some(&b) = sc.names.get(&name)
                && self.binding(b)?.decl_fn == fnode
            {
                let t = self.alloc()?;
                self.make_closure(fnode, t, FunctionKind::Normal)?;
                self.init_binding(b, t, self.sp(fnode))?;
            }
            self.release(m);
        }
        Ok(())
    }

    fn exit_scope(&mut self, s: u32) -> R<()> {
        let sc = self.scope(s)?;
        if let Some(m) = self.f.scope_marks.pop() {
            self.release(m);
        }
        self.f.env_regs.remove(&s);
        self.f.cur_scope = sc.parent;
        Ok(())
    }

    // ------------------------------------------------------------------
    // Functions
    // ------------------------------------------------------------------

    /// Compiles the function (or script) node `fnode` to a new entry of the
    /// program, and returns its index.
    fn compile_function(&mut self, fnode: u32, kind: FunctionKind) -> R<u32> {
        let nd = self.node(fnode)?;
        let sc_id = self
            .an
            .own_scope
            .get(fnode as usize)
            .copied()
            .unwrap_or(NONE);
        let sc = self.scope(sc_id)?;
        let index =
            u32::try_from(self.out.len()).map_err(|_| CompileError::TooLarge("functions"))?;
        self.out.push(None);
        // Parameters, name and body.
        let (nparams, length, body): (u32, u32, Option<u32>) = match nd.kind {
            NodeKind::Script | NodeKind::Module => (0, 0, None),
            NodeKind::ClassStaticBlock => (0, 0, Some(self.child(nd, 0)?)),
            k if scope::is_arrow_kind(k) => {
                let p = self.child(nd, 0)?;
                let pn = self.node(p)?;
                let (np, len) = if pn.kind == NodeKind::FormalParameters {
                    self.param_counts(p)?
                } else {
                    (1, 1)
                };
                (np, len, Some(self.child(nd, 1)?))
            }
            _ => {
                let p = self.child(nd, 1)?;
                let (np, len) = self.param_counts(p)?;
                (np, len, Some(self.child(nd, 2)?))
            }
        };
        let override_name = self.name_override.take();
        let name: Vec<u16> = match nd.kind {
            _ if override_name.is_some() => override_name.unwrap_or_default(),
            k if scope::is_decl_kind(k) || scope::is_fexpr_kind(k) => {
                let nm = self.child(nd, 0)?;
                if self.node(nm)?.kind == NodeKind::BindingIdentifier {
                    self.name_units(self.name_of(nm))?
                } else {
                    Vec::new()
                }
            }
            NodeKind::ClassDeclaration | NodeKind::ClassExpression => {
                let nm = self.child(nd, 0)?;
                if self.node(nm)?.kind == NodeKind::BindingIdentifier {
                    self.name_units(self.name_of(nm))?
                } else {
                    Vec::new()
                }
            }
            NodeKind::MethodDefinition => {
                let k = self.child(nd, 0)?;
                let kn = self.node(k)?;
                match kn.kind {
                    NodeKind::IdentifierName => literal::name_units_at(self.src, kn.start)?,
                    NodeKind::StringLiteral => literal::string_at(self.src, kn.start)?,
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        let span = Span {
            start: nd.start,
            end: nd.end,
        };
        let mut fresh = FnState::new(kind, sc.strict, span, nparams);
        fresh.fscope = sc_id;
        let flavor = if nd.kind == NodeKind::Module && self.module_tla {
            // ExecuteAsyncModule (§16.2.1.5.3†): the body is evaluated as an
            // async function body (AsyncBlockStart).
            Flavor::Async
        } else {
            scope::flavor_of(nd)
        };
        fresh.flavor = flavor;
        fresh.simple_params = match nd.kind {
            NodeKind::Script | NodeKind::Module | NodeKind::ClassStaticBlock => true,
            k if scope::is_arrow_kind(k) => {
                let p = self.child(nd, 0)?;
                self.node(p)?.kind != NodeKind::FormalParameters
                    || scope::is_simple_params(self.ast, p)?
            }
            _ => scope::is_simple_params(self.ast, self.child(nd, 1)?)?,
        };
        let saved = std::mem::replace(&mut self.f, fresh);
        let r = self.function_body(nd, sc_id, body);
        let st = std::mem::replace(&mut self.f, saved);
        r?;
        self.finish_function(
            index,
            st,
            FnMeta {
                name,
                kind,
                flavor,
                nparams,
                length,
                span,
            },
        )?;
        Ok(index)
    }

    /// Resolves labels and stores the function that `st` compiled as entry
    /// `index` of the program.
    fn finish_function(&mut self, index: u32, st: FnState, meta: FnMeta) -> R<()> {
        let FnMeta {
            name,
            kind,
            flavor,
            nparams,
            length,
            span,
        } = meta;
        let mut instrs = st.instrs;
        let spans = st.spans;
        // Resolve labels to op indices.
        let labels = st.labels;
        let resolve = |l: usize| -> R<u32> {
            labels
                .get(l)
                .copied()
                .flatten()
                .ok_or(CompileError::Internal("a label was never bound"))
        };
        for i in instrs.iter_mut() {
            if let Some(t) = i.target() {
                let to = resolve(t as usize)?;
                i.set_target(to);
            }
        }
        let mut handlers = Vec::new();
        for (a, b, c) in st.handlers {
            let (start, end, target) = (resolve(a)?, resolve(b)?, resolve(c)?);
            if start < end {
                handlers.push(Handler { start, end, target });
            }
        }
        let code = FunctionCode {
            name,
            kind,
            flavor,
            strict: st.strict,
            span,
            nparams,
            length,
            nregs: st.max_reg.saturating_sub(nparams),
            nics: st.nics,
            instrs,
            spans,
            consts: st.consts,
            handlers,
        };
        if let Some(slot) = self.out.get_mut(index as usize) {
            *slot = Some(code);
        }
        Ok(())
    }

    /// §16.1.7† GlobalDeclarationInstantiation, as the script's first op:
    /// `DeclareGlobals` over a record of the script's `var`s (the
    /// VarScopedDeclarations, step 5), its top-level functions (compiled here,
    /// to templates), the functions Annex B.3.2.2† hoists out of blocks (step
    /// 12) and its top-level `let`, `const` and `class` names (the
    /// LexicallyScopedDeclarations, step 13: bindings of the global declarative
    /// record, read and written as globals and initialized by
    /// [`Instr::InitGlobalLexical`]). No op when the script declares none of
    /// them.
    fn declare_globals(&mut self, sc_id: u32, sp: Span) -> R<()> {
        let sc = self.scope(sc_id)?;
        let mut entries: Vec<(usize, VarScoped)> = Vec::new();
        for &v in &self.an.global_vars {
            let vn = self.node(v)?;
            let name = self.name_units(self.name_of(v))?;
            entries.push((vn.start, VarScoped::Var(name)));
        }
        for &fnode in &sc.funcs {
            let fnn = self.node(fnode)?;
            let name_node = self.child(fnn, 0)?;
            let name = self.name_units(self.name_of(name_node))?;
            let func = self.compile_function(fnode, FunctionKind::Normal)?;
            entries.push((fnn.start, VarScoped::Function { name, func }));
        }
        entries.sort_by_key(|e| e.0);
        let mut annexb: Vec<(usize, Vec<u16>)> = Vec::new();
        for (&fnode, target) in &self.an.annexb {
            if let Target::Global(g) = *target {
                annexb.push((self.node(fnode)?.start, self.name_units(g)?));
            }
        }
        annexb.sort_by_key(|e| e.0);
        let mut lexical = Vec::new();
        for &(name, is_const) in &self.an.global_lexicals {
            lexical.push((self.name_units(name)?, is_const));
        }
        let decls = GlobalDecls {
            lexical,
            var_scoped: entries.into_iter().map(|e| e.1).collect(),
            annexb: annexb.into_iter().map(|e| e.1).collect(),
        };
        if decls.var_scoped.is_empty() && decls.annexb.is_empty() && decls.lexical.is_empty() {
            return Ok(());
        }
        let k = self.konst(Const::GlobalDeclarations(decls))?;
        self.emit(Instr::DeclareGlobals { k }, sp)
    }

    /// Compiles the module's top-level function declarations to templates (the
    /// runtime instantiates them when it links the module, §16.2.1.6.4†
    /// step 27, and the record lists them: [`ModuleBindingInit::Function`]).
    fn module_functions(&mut self, sc_id: u32) -> R<()> {
        let sc = self.scope(sc_id)?;
        for &fnode in &sc.funcs {
            let fnn = self.node(fnode)?;
            let name_node = self.child(fnn, 0)?;
            if self.node(name_node)?.kind != NodeKind::BindingIdentifier {
                // `export default function () {}` is named "default"
                // (§16.2.3.7†: the function's name is "default").
                self.name_override = Some("default".encode_utf16().collect());
            }
            let idx = self.compile_function(fnode, FunctionKind::Normal)?;
            self.name_override = None;
            self.module_fns.push((fnode, idx));
        }
        Ok(())
    }

    /// The prologue, the body and the implicit return of function `nd`.
    fn function_body(&mut self, nd: &Node, sc_id: u32, body: Option<u32>) -> R<()> {
        let span = self.f.span;
        let start = Span {
            start: span.start,
            end: span.start,
        };
        let end = Span {
            start: span.end,
            end: span.end,
        };
        // The environment the closure was created in (§10.2.3 [[Environment]]).
        let base = self.alloc()?;
        self.f.base_env = base;
        // Eval code is the main function of its program, and runs as a
        // closure over the caller's environment (PerformEval §19.2.1.1 step
        // 16.a: lexEnv's outer environment).
        let eval_main = self.f.kind == FunctionKind::Script && self.an.eval.is_some();
        if self.f.kind == FunctionKind::Script && !eval_main {
            self.emit(Instr::LoadUndefined { dst: base }, start)?;
        } else {
            self.emit(Instr::GetCalleeEnv { dst: base }, start)?;
        }
        if eval_main {
            // The completion value of the eval code (PerformEval steps 29.a
            // and 30): see `Cg::stmt`.
            let c = self.alloc()?;
            self.emit(Instr::LoadUndefined { dst: c }, start)?;
            self.f.completion = Some(c);
        } else if self.f.kind == FunctionKind::Script {
            self.declare_globals(sc_id, start)?;
        }
        if self.f.kind == FunctionKind::Module {
            self.module_functions(sc_id)?;
        }
        self.enter_scope(sc_id, start)?;
        self.function_prologue(nd, start)?;
        if eval_main {
            self.eval_functions(sc_id, start)?;
        }
        // The body's own scope, when the parameters have expressions (§10.2.11†
        // step 28).
        let body_scope = match body {
            Some(b) if self.node(b)?.kind == NodeKind::FunctionBody => {
                self.an.own_scope.get(b as usize).copied().unwrap_or(NONE)
            }
            _ => NONE,
        };
        if body_scope != NONE {
            self.enter_scope(body_scope, start)?;
        }
        if matches!(self.f.flavor, Flavor::Generator | Flavor::AsyncGenerator) {
            // EvaluateGeneratorBody §15.5.2† steps 2 to 4: the generator object
            // is created after FunctionDeclarationInstantiation (step 1), which
            // this prologue was, and returned to the caller.
            self.emit(Instr::GeneratorStart, start)?;
        }
        match nd.kind {
            NodeKind::Script | NodeKind::Module => {
                for &c in &nd.children {
                    self.stmt(c, &[])?;
                }
            }
            _ => {
                let b = body.ok_or(CompileError::Internal("function without a body"))?;
                let bn = self.node(b)?;
                if bn.kind == NodeKind::FunctionBody {
                    for &c in &bn.children {
                        self.stmt(c, &[])?;
                    }
                } else {
                    // An arrow function's expression body (§15.3.4: the body is
                    // returned).
                    let m = self.mark();
                    let r = self.expr_any(b)?;
                    self.emit_return(r, self.sp(b))?;
                    self.release(m);
                }
            }
        }
        if body_scope != NONE {
            self.exit_scope(body_scope)?;
        }
        if let Some(c) = self.f.completion {
            return self.emit_return(c, end);
        }
        let m = self.mark();
        let t = self.alloc()?;
        self.emit(Instr::LoadUndefined { dst: t }, end)?;
        self.emit_return(t, end)?;
        self.release(m);
        Ok(())
    }

    /// `dst := a closure of the function at fnode`, over the current environment.
    fn make_closure(&mut self, fnode: u32, dst: Reg, kind: FunctionKind) -> R<()> {
        let id = self.compile_function(fnode, kind)?;
        let env = self.current_env_reg()?;
        self.emit(Instr::NewClosure { dst, func: id, env }, self.sp(fnode))
    }

    // ------------------------------------------------------------------
    // Statements
    // ------------------------------------------------------------------

    fn stmts(&mut self, list: &[u32]) -> R<()> {
        for &c in list {
            self.stmt(c, &[])?;
        }
        Ok(())
    }

    /// Compiles statement `n`; `labels` are the labels directly on it.
    fn stmt(&mut self, n: u32, labels: &[u32]) -> R<()> {
        let nd = self.node(n)?;
        let sp = self.sp(n);
        // The completion value of eval code (§6.2.4.4 UpdateEmpty and the
        // Evaluation of each statement): an expression statement's value is
        // the completion value; a declaration, an empty statement or a block
        // of them leaves it; `if`, the loops, `switch`, `try` and `with` start
        // from undefined, which their body's value replaces (each ends in
        // UpdateEmpty(C, undefined): §14.6.2, §14.7.1.2, §14.12.4, §14.15.3,
        // §14.11.2).
        if let Some(c) = self.f.completion
            && matches!(
                nd.kind,
                NodeKind::IfStatement
                    | NodeKind::WhileStatement
                    | NodeKind::DoWhileStatement
                    | NodeKind::ForStatement
                    | NodeKind::ForInStatement
                    | NodeKind::ForOfStatement
                    | NodeKind::SwitchStatement
                    | NodeKind::TryStatement
                    | NodeKind::WithStatement
            )
        {
            self.emit(Instr::LoadUndefined { dst: c }, sp)?;
        }
        match nd.kind {
            NodeKind::EmptyStatement | NodeKind::DebuggerStatement => Ok(()),
            NodeKind::ExpressionStatement => {
                let e = self.child(nd, 0)?;
                let dst = self.f.completion;
                self.expr_to(e, dst, true)
            }
            NodeKind::VariableStatement | NodeKind::VariableDeclarationList => {
                for &d in &nd.children {
                    self.var_declaration(d)?;
                }
                Ok(())
            }
            NodeKind::LexicalDeclaration => {
                for &d in &nd.children {
                    self.lexical_binding(d)?;
                }
                Ok(())
            }
            NodeKind::BlockStatement => {
                let s = self.an.own_scope.get(n as usize).copied().unwrap_or(NONE);
                self.enter_scope(s, sp)?;
                self.stmts(&nd.children)?;
                self.exit_scope(s)
            }
            NodeKind::IfStatement => {
                let (test, cons, alt) =
                    (self.child(nd, 0)?, self.child(nd, 1)?, self.child(nd, 2)?);
                let else_l = self.label();
                let m = self.mark();
                let c = self.expr_any(test)?;
                self.jump_if_false(c, else_l, self.sp(test))?;
                self.release(m);
                self.if_clause(cons)?;
                if self.node(alt)?.kind == NodeKind::Absent {
                    self.bind(else_l)
                } else {
                    let end_l = self.label();
                    self.jump(end_l, sp)?;
                    self.bind(else_l)?;
                    self.if_clause(alt)?;
                    self.bind(end_l)
                }
            }
            NodeKind::WhileStatement => self.while_stmt(nd, sp, labels),
            NodeKind::DoWhileStatement => self.do_while_stmt(nd, sp, labels),
            NodeKind::ForStatement => self.for_stmt(n, nd, sp, labels),
            NodeKind::ForInStatement | NodeKind::ForOfStatement => {
                self.for_in_of(n, nd, sp, labels)
            }
            NodeKind::ClassDeclaration => self.class_declaration(n),
            // ImportDeclaration evaluation (§16.2.2†) is "Return empty": the
            // imports were bound when the module was linked.
            NodeKind::ImportDeclaration => Ok(()),
            NodeKind::ExportDeclaration => self.export_declaration(nd),
            NodeKind::SwitchStatement => self.switch_stmt(n, nd, sp, labels),
            NodeKind::LabelledStatement => {
                let lab = self.child(nd, 0)?;
                let body = self.child(nd, 1)?;
                let mut all = labels.to_vec();
                all.push(self.name_of(lab));
                let bn = self.node(body)?;
                match bn.kind {
                    NodeKind::WhileStatement
                    | NodeKind::DoWhileStatement
                    | NodeKind::ForStatement
                    | NodeKind::ForInStatement
                    | NodeKind::ForOfStatement
                    | NodeKind::SwitchStatement
                    | NodeKind::LabelledStatement => self.stmt(body, &all),
                    _ => {
                        let brk = self.label();
                        self.f.ctl.push(Ctl::Labelled { labels: all, brk });
                        self.stmt(body, &[])?;
                        self.f.ctl.pop();
                        self.bind(brk)
                    }
                }
            }
            NodeKind::BreakStatement | NodeKind::ContinueStatement => {
                let is_break = nd.kind == NodeKind::BreakStatement;
                let lab = self.child(nd, 0)?;
                let label = if self.node(lab)?.kind == NodeKind::LabelIdentifier {
                    Some(self.name_of(lab))
                } else {
                    None
                };
                let target = self.find_target(is_break, label)?;
                let exit = if is_break {
                    Exit::Break(target)
                } else {
                    Exit::Continue(target)
                };
                self.emit_exit(exit, None, sp)
            }
            NodeKind::ReturnStatement => {
                let e = self.child(nd, 0)?;
                let m = self.mark();
                let r = if self.node(e)?.kind == NodeKind::Absent {
                    let t = self.alloc()?;
                    self.emit(Instr::LoadUndefined { dst: t }, sp)?;
                    t
                } else if self.f.flavor == Flavor::AsyncGenerator {
                    // §14.10.1 ReturnStatement evaluation step 3.b: in an async
                    // generator the operand is awaited first.
                    let v = self.alloc()?;
                    let e = self.expr_any(e)?;
                    self.emit_await(e, v, sp)?;
                    v
                } else {
                    self.expr_any(e)?
                };
                self.emit_exit(Exit::Return, Some(r), sp)?;
                self.release(m);
                Ok(())
            }
            NodeKind::ThrowStatement => {
                let e = self.child(nd, 0)?;
                let m = self.mark();
                let r = self.expr_any(e)?;
                self.emit(Instr::Throw { src: r }, sp)?;
                self.release(m);
                Ok(())
            }
            NodeKind::TryStatement => self.try_stmt(nd, sp),
            NodeKind::WithStatement => {
                // §14.11.2† WithStatement evaluation: "Let obj be ?
                // ToObject(? GetValue(val))" (step 2), a new object
                // environment over it (steps 3 and 4), then the body.
                let (e, body) = (self.child(nd, 0)?, self.child(nd, 1)?);
                let s = self.an.own_scope.get(n as usize).copied().unwrap_or(NONE);
                let m = self.mark();
                let obj = self.alloc()?;
                {
                    let m2 = self.mark();
                    let v = self.expr_any(e)?;
                    self.emit(Instr::ToObject { dst: obj, src: v }, self.sp(e))?;
                    self.release(m2);
                }
                self.enter_scope(s, sp)?;
                let wb = self
                    .an
                    .dyn_binding
                    .get(&s)
                    .copied()
                    .ok_or(CompileError::Internal("with scope without a binding"))?;
                self.init_binding(wb, obj, sp)?;
                self.stmt(body, &[])?;
                self.exit_scope(s)?;
                self.release(m);
                Ok(())
            }
            NodeKind::FunctionDeclaration => self.annexb_copy(n, sp),
            // Hoisted to the entry of their scope; Annex B.3.3 does not apply to
            // generators and async functions.
            NodeKind::GeneratorDeclaration
            | NodeKind::AsyncFunctionDeclaration
            | NodeKind::AsyncGeneratorDeclaration => Ok(()),
            _ => Err(CompileError::Internal("unexpected statement kind")),
        }
    }

    /// A clause of an `if`: a function declaration there is treated as if it
    /// were in a block of its own (Annex B.3.4†).
    fn if_clause(&mut self, c: u32) -> R<()> {
        match self.an.implicit_blocks.get(&c) {
            Some(&s) => {
                self.enter_scope(s, self.sp(c))?;
                self.stmt(c, &[])?;
                self.exit_scope(s)
            }
            None => self.stmt(c, &[]),
        }
    }

    /// `var a = e, b;`: an initializer is an assignment to the name (a `var`
    /// inside a `catch (a)` assigns the parameter: Annex B.3.4).
    fn var_declaration(&mut self, d: u32) -> R<()> {
        let nd = self.node(d)?;
        let (target, init) = (self.child(nd, 0)?, self.child(nd, 1)?);
        if self.node(init)?.kind == NodeKind::Absent {
            return Ok(());
        }
        if self.is_pattern(target)? {
            return self.destructure_init(target, init, patterns::Mode::Write);
        }
        self.assign_to_ident(target, init, false)
    }

    /// `let a = e, b;` and `const c = e;`: the initialization of the binding
    /// (§14.3.1.2 step 3 InitializeReferencedBinding).
    fn lexical_binding(&mut self, d: u32) -> R<()> {
        let nd = self.node(d)?;
        let (target, init) = (self.child(nd, 0)?, self.child(nd, 1)?);
        if self.node(init)?.kind == NodeKind::Absent {
            // `let a;` initializes to undefined (§14.3.1.2 step 3.b).
            let m = self.mark();
            let t = self.alloc()?;
            self.emit(Instr::LoadUndefined { dst: t }, self.sp(d))?;
            self.init_ident(target, t, self.sp(d))?;
            self.release(m);
            return Ok(());
        }
        if self.is_pattern(target)? {
            return self.destructure_init(target, init, patterns::Mode::Init);
        }
        self.assign_to_ident(target, init, true)
    }

    /// Evaluates `init` and stores it in the binding that identifier `target`
    /// names: initialization if `is_init`, else assignment.
    fn assign_to_ident(&mut self, target: u32, init: u32, is_init: bool) -> R<()> {
        let sp = self.sp(target);
        // §14.3.2.1† and §14.3.1.2† step 3.a: NamedEvaluation of an anonymous
        // function or class definition with the binding's name.
        self.named_ident(init, target)?;
        let b = self.res(target);
        if b != NONE {
            let bd = self.binding(b)?;
            if !bd.captured && (is_init || self.simple_local(target)?.is_some()) {
                let r = self.reg_of(b)?;
                return self.expr_to(init, Some(r), false);
            }
        }
        let m = self.mark();
        let v = self.expr_any(init)?;
        if is_init {
            self.init_ident(target, v, sp)?;
        } else {
            self.write_ident(target, v)?;
        }
        self.release(m);
        Ok(())
    }

    /// Annex B.3.3.1: evaluating a block-level function declaration copies the
    /// block's binding to the variable of the same name.
    fn annexb_copy(&mut self, n: u32, sp: Span) -> R<()> {
        let Some(&target) = self.an.annexb.get(&n) else {
            return Ok(());
        };
        let nd = self.node(n)?;
        let name_node = self.child(nd, 0)?;
        let name = self.name_of(name_node);
        let owner = self.an.owner_scope.get(n as usize).copied().unwrap_or(NONE);
        let block_b = *self
            .scope(owner)?
            .names
            .get(&name)
            .ok_or(CompileError::Internal("block function has no binding"))?;
        let m = self.mark();
        let t = self.alloc()?;
        self.read_binding(block_b, self.node(n)?.end, t, sp)?;
        match target {
            Target::Binding(b) => self.init_binding(b, t, sp)?,
            // Sloppy eval code in a function: varEnv is the caller's variable
            // object (B.3.2.3's replacement of FunctionDeclaration evaluation:
            // "Perform ? gEnv.SetMutableBinding(F, fObj, false)").
            Target::Global(g) if self.eval_var_scope() != NONE => {
                let key = self.konst(Const::String(self.name_units(g)?))?;
                let obj = self.eval_var_object(sp)?;
                self.emit(
                    Instr::WithSet {
                        obj,
                        key,
                        val: t,
                        strict: false,
                    },
                    sp,
                )?;
            }
            Target::Global(g) => {
                let key = self.konst(Const::String(self.name_units(g)?))?;
                let ic = self.ic();
                self.emit(Instr::SetGlobal { key, src: t, ic }, sp)?;
            }
        }
        self.release(m);
        Ok(())
    }

    fn while_stmt(&mut self, nd: &Node, sp: Span, labels: &[u32]) -> R<()> {
        let (test, body) = (self.child(nd, 0)?, self.child(nd, 1)?);
        let top = self.label();
        let end = self.label();
        self.bind(top)?;
        let m = self.mark();
        let c = self.expr_any(test)?;
        self.jump_if_false(c, end, self.sp(test))?;
        self.release(m);
        self.f.ctl.push(Ctl::Loop {
            labels: labels.to_vec(),
            brk: end,
            cont: top,
            close: None,
        });
        self.stmt(body, &[])?;
        self.f.ctl.pop();
        self.jump(top, sp)?;
        self.bind(end)
    }

    fn do_while_stmt(&mut self, nd: &Node, sp: Span, labels: &[u32]) -> R<()> {
        let (body, test) = (self.child(nd, 0)?, self.child(nd, 1)?);
        let top = self.label();
        let cont = self.label();
        let end = self.label();
        self.bind(top)?;
        self.f.ctl.push(Ctl::Loop {
            labels: labels.to_vec(),
            brk: end,
            cont,
            close: None,
        });
        self.stmt(body, &[])?;
        self.f.ctl.pop();
        self.bind(cont)?;
        let m = self.mark();
        let c = self.expr_any(test)?;
        self.jump_if_false(c, end, self.sp(test))?;
        self.release(m);
        self.jump(top, sp)?;
        self.bind(end)
    }

    fn for_stmt(&mut self, n: u32, nd: &Node, sp: Span, labels: &[u32]) -> R<()> {
        let (init, test, update, body) = (
            self.child(nd, 0)?,
            self.child(nd, 1)?,
            self.child(nd, 2)?,
            self.child(nd, 3)?,
        );
        let s = self.an.own_scope.get(n as usize).copied().unwrap_or(NONE);
        if s != NONE {
            self.enter_scope(s, sp)?;
        }
        let initn = self.node(init)?;
        match initn.kind {
            NodeKind::Absent => {}
            NodeKind::LexicalDeclaration | NodeKind::VariableDeclarationList => {
                self.stmt(init, &[])?
            }
            _ => self.expr_to(init, None, true)?,
        }
        let per_iteration = s != NONE && self.scope(s)?.has_env();
        if per_iteration {
            self.copy_env(s, sp)?;
        }
        let top = self.label();
        let cont = self.label();
        let end = self.label();
        self.bind(top)?;
        if self.node(test)?.kind != NodeKind::Absent {
            let m = self.mark();
            let c = self.expr_any(test)?;
            self.jump_if_false(c, end, self.sp(test))?;
            self.release(m);
        }
        self.f.ctl.push(Ctl::Loop {
            labels: labels.to_vec(),
            brk: end,
            cont,
            close: None,
        });
        self.stmt(body, &[])?;
        self.f.ctl.pop();
        self.bind(cont)?;
        if per_iteration {
            self.copy_env(s, sp)?;
        }
        if self.node(update)?.kind != NodeKind::Absent {
            self.expr_to(update, None, true)?;
        }
        self.jump(top, sp)?;
        self.bind(end)?;
        if s != NONE {
            self.exit_scope(s)?;
        }
        Ok(())
    }

    /// §14.7.4.4 CreatePerIterationEnvironment: a fresh environment object
    /// with the current values of the loop's bindings, so that a closure made
    /// in one iteration keeps that iteration's values.
    fn copy_env(&mut self, s: u32, sp: Span) -> R<()> {
        let sc = self.scope(s)?;
        let env = *self
            .f
            .env_regs
            .get(&s)
            .ok_or(CompileError::Internal("loop scope has no environment"))?;
        let m = self.mark();
        let parent = self.alloc()?;
        let fresh = self.alloc()?;
        let t = self.alloc()?;
        self.emit(Instr::GetEnvParent { dst: parent, env }, sp)?;
        self.emit(
            Instr::NewEnv {
                dst: fresh,
                parent,
                size: sc.env_size,
            },
            sp,
        )?;
        for &b in &sc.bindings {
            let bd = self.binding(b)?;
            if bd.captured {
                self.emit(
                    Instr::GetEnvSlot {
                        dst: t,
                        env,
                        idx: bd.slot,
                    },
                    sp,
                )?;
                self.emit(
                    Instr::SetEnvSlot {
                        env: fresh,
                        idx: bd.slot,
                        src: t,
                    },
                    sp,
                )?;
            }
        }
        self.emit(
            Instr::Move {
                dst: env,
                src: fresh,
            },
            sp,
        )?;
        self.release(m);
        Ok(())
    }

    /// §14.12.4 CaseBlockEvaluation: the discriminant, the case tests in
    /// order by `===`, then the default clause, then the clauses from the one
    /// chosen on, falling through.
    fn switch_stmt(&mut self, n: u32, nd: &Node, sp: Span, labels: &[u32]) -> R<()> {
        let disc = self.child(nd, 0)?;
        let m = self.mark();
        let d = self.alloc()?;
        self.expr_to(disc, Some(d), true)?;
        let s = self.an.own_scope.get(n as usize).copied().unwrap_or(NONE);
        self.enter_scope(s, sp)?;
        let end = self.label();
        let mut body_labels = Vec::new();
        let mut default_l: Option<usize> = None;
        let clauses: Vec<u32> = nd.children.iter().skip(1).copied().collect();
        for &c in &clauses {
            let l = self.label();
            body_labels.push(l);
            if self.node(c)?.kind == NodeKind::DefaultClause {
                default_l = Some(l);
            }
        }
        for (i, &c) in clauses.iter().enumerate() {
            let cn = self.node(c)?;
            if cn.kind == NodeKind::CaseClause {
                let test = self.child(cn, 0)?;
                let m2 = self.mark();
                let t = self.expr_any(test)?;
                let r = self.alloc()?;
                self.emit(Instr::StrictEq { dst: r, a: d, b: t }, self.sp(test))?;
                let l = *body_labels
                    .get(i)
                    .ok_or(CompileError::Internal("clause label"))?;
                self.jump_if_true(r, l, self.sp(test))?;
                self.release(m2);
            }
        }
        self.jump(default_l.unwrap_or(end), sp)?;
        self.f.ctl.push(Ctl::Switch {
            labels: labels.to_vec(),
            brk: end,
        });
        for (i, &c) in clauses.iter().enumerate() {
            let cn = self.node(c)?;
            self.bind(
                *body_labels
                    .get(i)
                    .ok_or(CompileError::Internal("clause label"))?,
            )?;
            let skip = if cn.kind == NodeKind::CaseClause {
                1
            } else {
                0
            };
            let list: Vec<u32> = cn.children.iter().skip(skip).copied().collect();
            self.stmts(&list)?;
        }
        self.f.ctl.pop();
        self.bind(end)?;
        self.exit_scope(s)?;
        self.release(m);
        Ok(())
    }

    /// The control-stack index a `break` or `continue` (with `label`) goes to.
    fn find_target(&self, is_break: bool, label: Option<u32>) -> R<usize> {
        let mut i = self.f.ctl.len();
        while i > 0 {
            i = i.saturating_sub(1);
            let entry = self
                .f
                .ctl
                .get(i)
                .ok_or(CompileError::Internal("control stack"))?;
            match (entry, label) {
                (Ctl::Loop { .. }, None) => return Ok(i),
                (Ctl::Switch { .. }, None) if is_break => return Ok(i),
                (Ctl::Loop { labels, .. }, Some(l))
                | (Ctl::Switch { labels, .. }, Some(l))
                | (Ctl::Labelled { labels, .. }, Some(l))
                    if labels.contains(&l) && (is_break || matches!(entry, Ctl::Loop { .. })) =>
                {
                    return Ok(i);
                }
                _ => {}
            }
        }
        Err(CompileError::Internal("break or continue without a target"))
    }

    /// A `break`, `continue` or `return` from the current position: a jump to the
    /// target, or, if a `finally` lies between, into it with a code for where to
    /// go afterwards (§14.15.3 and §14.10.1: the finally block runs, then the
    /// completion continues).
    fn emit_exit(&mut self, exit: Exit, val: Option<Reg>, sp: Span) -> R<()> {
        let mut idx = self.f.ctl.len();
        while idx > 0 {
            idx = idx.saturating_sub(1);
            let entry = self
                .f
                .ctl
                .get_mut(idx)
                .ok_or(CompileError::Internal("control stack"))?;
            match entry {
                Ctl::Finally {
                    fin,
                    ctype,
                    cvalue,
                    pending,
                } => {
                    let code = i32::try_from(pending.len().saturating_add(2))
                        .map_err(|_| CompileError::TooLarge("completions of a finally"))?;
                    pending.push(exit);
                    let (fin, ctype, cvalue) = (*fin, *ctype, *cvalue);
                    if let Some(v) = val {
                        self.emit(
                            Instr::Move {
                                dst: cvalue,
                                src: v,
                            },
                            sp,
                        )?;
                    }
                    self.load_int(ctype, code, sp)?;
                    return self.jump(fin, sp);
                }
                Ctl::Loop {
                    brk, cont, close, ..
                } => {
                    let (brk, cont, close) = (*brk, *cont, *close);
                    match exit {
                        Exit::Continue(t) if t == idx => return self.jump(cont, sp),
                        Exit::Break(t) if t == idx => {
                            self.emit_iter_close(close, sp)?;
                            return self.jump(brk, sp);
                        }
                        // Leaving the loop some other way (an outer `break` or
                        // `continue`, or `return`): close the iterator first
                        // (§14.7.5.7† ForIn/OfBodyEvaluation step 6.l: IteratorClose
                        // of the abrupt completion).
                        _ => self.emit_iter_close(close, sp)?,
                    }
                }
                Ctl::Switch { brk, .. } | Ctl::Labelled { brk, .. } => {
                    if let Exit::Break(t) = exit
                        && t == idx
                    {
                        let l = *brk;
                        return self.jump(l, sp);
                    }
                }
            }
        }
        match (exit, val) {
            (Exit::Return, Some(v)) => self.emit_return(v, sp),
            _ => Err(CompileError::Internal("exit without a target")),
        }
    }

    /// §14.15.3 and §14.15.4: `try` with `catch`, `finally` or both.
    ///
    /// Layout, with the finally parts only if there is a `finally`:
    /// ```text
    /// try block                 <- protected by catch_l (and exc_l)
    /// jump norm
    /// catch_l: GetException; catch block        <- protected by exc_l
    /// jump norm
    /// exc_l: GetException cvalue; ctype := 1; jump fin
    /// norm: ctype := 0
    /// fin: finally block; dispatch on ctype
    /// ```
    fn try_stmt(&mut self, nd: &Node, sp: Span) -> R<()> {
        let (block, catch, fin) = (self.child(nd, 0)?, self.child(nd, 1)?, self.child(nd, 2)?);
        let has_catch = self.node(catch)?.kind == NodeKind::Catch;
        let has_fin = self.node(fin)?.kind == NodeKind::Finally;
        let m = self.mark();
        let (ctype, cvalue) = if has_fin {
            (self.alloc()?, self.alloc()?)
        } else {
            (0, 0)
        };
        let fin_l = self.label();
        let norm_l = self.label();
        if has_fin {
            self.f.ctl.push(Ctl::Finally {
                fin: fin_l,
                ctype,
                cvalue,
                pending: Vec::new(),
            });
        }
        let try_start = self.label();
        let try_end = self.label();
        let catch_l = self.label();
        let catch_end = self.label();
        self.bind(try_start)?;
        self.stmt(block, &[])?;
        self.bind(try_end)?;
        self.jump(norm_l, sp)?;
        if has_catch {
            self.bind(catch_l)?;
            let cn = self.node(catch)?;
            let (param, cblock) = (self.child(cn, 0)?, self.child(cn, 1)?);
            let cs = self
                .an
                .own_scope
                .get(catch as usize)
                .copied()
                .unwrap_or(NONE);
            let m2 = self.mark();
            let e = self.alloc()?;
            self.emit(Instr::GetException { dst: e }, self.sp(catch))?;
            self.enter_scope(cs, self.sp(catch))?;
            if self.node(param)?.kind == NodeKind::BindingIdentifier {
                let name = self.name_of(param);
                if let Some(&b) = self.scope(cs)?.names.get(&name) {
                    self.init_binding(b, e, self.sp(param))?;
                }
            } else if self.is_pattern(param)? {
                self.destructure(param, e, patterns::Mode::Init)?;
            }
            self.stmt(cblock, &[])?;
            self.exit_scope(cs)?;
            self.release(m2);
            self.bind(catch_end)?;
            self.jump(norm_l, sp)?;
            self.f.handlers.push((try_start, try_end, catch_l));
        }
        if has_fin {
            let exc_l = self.label();
            self.bind(exc_l)?;
            self.emit(Instr::GetException { dst: cvalue }, self.sp(fin))?;
            self.load_int(ctype, 1, self.sp(fin))?;
            self.jump(fin_l, self.sp(fin))?;
            let covered_end = if has_catch { catch_end } else { try_end };
            self.f.handlers.push((try_start, covered_end, exc_l));
            self.bind(norm_l)?;
            self.load_int(ctype, 0, self.sp(fin))?;
            self.bind(fin_l)?;
            let pending = match self.f.ctl.pop() {
                Some(Ctl::Finally { pending, .. }) => pending,
                _ => return Err(CompileError::Internal("control stack")),
            };
            let fb = self.child(self.node(fin)?, 0)?;
            // A `finally` block that completes normally leaves the completion
            // value as the `try` block or the `catch` left it (§14.15.3: "If F
            // is a normal completion, set F to C"): its own expression
            // statements write a scratch register.
            let saved = self.f.completion;
            if saved.is_some() {
                let scratch = self.alloc()?;
                self.f.completion = Some(scratch);
            }
            let r = self.stmt(fb, &[]);
            self.f.completion = saved;
            r?;
            // Dispatch on how the finally was entered: 1 rethrows, each later
            // code continues a `break`, `continue` or `return` from here.
            let fsp = self.sp(fin);
            let m3 = self.mark();
            let k = self.alloc()?;
            let c = self.alloc()?;
            let next = self.label();
            self.load_int(k, 1, fsp)?;
            self.emit(
                Instr::StrictEq {
                    dst: c,
                    a: ctype,
                    b: k,
                },
                fsp,
            )?;
            self.jump_if_false(c, next, fsp)?;
            self.emit(Instr::Throw { src: cvalue }, fsp)?;
            self.bind(next)?;
            for (i, ex) in pending.iter().enumerate() {
                let code = i32::try_from(i.saturating_add(2))
                    .map_err(|_| CompileError::TooLarge("completions"))?;
                let next = self.label();
                self.load_int(k, code, fsp)?;
                self.emit(
                    Instr::StrictEq {
                        dst: c,
                        a: ctype,
                        b: k,
                    },
                    fsp,
                )?;
                self.jump_if_false(c, next, fsp)?;
                let val = if matches!(ex, Exit::Return) {
                    Some(cvalue)
                } else {
                    None
                };
                self.emit_exit(*ex, val, fsp)?;
                self.bind(next)?;
            }
            self.release(m3);
        } else {
            self.bind(norm_l)?;
        }
        self.release(m);
        Ok(())
    }

    // ------------------------------------------------------------------
    // Expressions
    // ------------------------------------------------------------------

    /// Compiles `n` and returns the register holding its value: the register
    /// of a local binding if that is all `n` is, else a fresh temporary
    /// (released by the caller's `release`).
    fn expr_any(&mut self, n: u32) -> R<Reg> {
        let n = self.unparen(n)?;
        let nd = self.node(n)?;
        if nd.kind == NodeKind::IdentifierReference
            && let Some(r) = self.simple_local(n)?
        {
            return Ok(r);
        }
        let t = self.alloc()?;
        self.expr_to(n, Some(t), true)?;
        Ok(t)
    }

    /// As [`Self::expr_any`], for an operand that is evaluated before the
    /// expressions `later`: if one of them can assign a local variable, the
    /// operand's value is copied out of the variable's register first
    /// (§13.15.2 evaluates the left operand before the right).
    fn operand(&mut self, n: u32, later: &[u32]) -> R<Reg> {
        let before = self.mark();
        let r = self.expr_any(n)?;
        if r < before
            && later.iter().any(|&l| {
                self.an
                    .contains_assign
                    .get(l as usize)
                    .copied()
                    .unwrap_or(false)
            })
        {
            let t = self.alloc()?;
            self.emit(Instr::Move { dst: t, src: r }, self.sp(n))?;
            return Ok(t);
        }
        Ok(r)
    }

    /// Compiles `n` into `dst` (`None`: the value is not needed). `early_ok`
    /// says `dst` may be written before `n` has read everything it reads (it
    /// is a temporary); if not, only a kind that writes it last is compiled
    /// straight into it.
    fn expr_to(&mut self, n: u32, dst: Option<Reg>, early_ok: bool) -> R<()> {
        let nd = self.node(n)?;
        let sp = self.sp(n);
        if nd.kind == NodeKind::ParenthesizedExpression {
            let c = self.child(nd, 0)?;
            return self.expr_to(c, dst, early_ok);
        }
        if let Some(d) = dst
            && !early_ok
            && !final_op_kind(nd.kind)
        {
            let m = self.mark();
            let t = self.alloc()?;
            self.expr_to(n, Some(t), true)?;
            self.emit(Instr::Move { dst: d, src: t }, sp)?;
            self.release(m);
            return Ok(());
        }
        match nd.kind {
            NodeKind::AssignmentExpression => return self.assignment(n, nd, dst),
            NodeKind::UpdateExpression => return self.update(n, nd, dst),
            NodeKind::Expression => {
                let last = nd.children.len().saturating_sub(1);
                for (i, &c) in nd.children.iter().enumerate() {
                    if i == last {
                        self.expr_to(c, dst, early_ok)?;
                    } else {
                        self.expr_to(c, None, true)?;
                    }
                }
                return Ok(());
            }
            _ => {}
        }
        let m = self.mark();
        let d = match dst {
            Some(d) => d,
            None => self.alloc()?,
        };
        self.expr_value(n, nd, d, sp)?;
        self.release(m);
        Ok(())
    }

    fn load_number(&mut self, d: Reg, nd: &Node, negate: bool, sp: Span) -> R<()> {
        match literal::number_at(self.src, nd.start, nd.end)? {
            Number::Value(v) => {
                let v = if negate { -v } else { v };
                let is_int = v.fract() == 0.0
                    && v >= f64::from(i32::MIN)
                    && v <= f64::from(i32::MAX)
                    && !(v == 0.0 && v.is_sign_negative());
                if is_int {
                    self.load_int(d, v as i32, sp)
                } else {
                    let k = self.konst(Const::Number(v.to_bits()))?;
                    self.emit(Instr::LoadConst { dst: d, k }, sp)
                }
            }
            Number::BigInt(digits) => {
                let k = self.konst(Const::BigInt(digits))?;
                self.emit(Instr::LoadConst { dst: d, k }, sp)?;
                if negate {
                    self.emit(Instr::Neg { dst: d, src: d }, sp)?;
                }
                Ok(())
            }
        }
    }

    /// Everything but assignment, update and the comma operator, into `d`.
    fn expr_value(&mut self, n: u32, nd: &Node, d: Reg, sp: Span) -> R<()> {
        // §13.10.1† `#x in obj`: the left side is a private name, not an expression.
        if nd.kind == NodeKind::RelationalExpression
            && nd.op == AOp::In
            && self.node(self.child(nd, 0)?)?.kind == NodeKind::PrivateIdentifier
        {
            let (l, r) = (self.child(nd, 0)?, self.child(nd, 1)?);
            let m = self.mark();
            let name = self.alloc()?;
            self.read_private_name(l, name)?;
            let obj = self.expr_any(r)?;
            self.emit(Instr::HasPrivate { dst: d, name, obj }, sp)?;
            self.release(m);
            return Ok(());
        }
        match nd.kind {
            NodeKind::NumericLiteral => self.load_number(d, nd, false, sp),
            NodeKind::StringLiteral => {
                let units = literal::string_at(self.src, nd.start)?;
                let k = self.konst(Const::String(units))?;
                self.emit(Instr::LoadConst { dst: d, k }, sp)
            }
            NodeKind::NullLiteral => self.emit(Instr::LoadNull { dst: d }, sp),
            NodeKind::RegularExpressionLiteral => {
                // §13.2.7.3† RegularExpressionLiteral evaluation: a new RegExp
                // object per evaluation, from the pattern and the flags.
                let (pattern, flags) = literal::regex_at(self.src, nd.start, nd.end)?;
                let k = self.konst(Const::RegExp(RegExpSite { pattern, flags }))?;
                self.emit(Instr::NewRegExp { dst: d, k }, sp)
            }
            NodeKind::BooleanLiteral => {
                let flag = self.src.get(nd.start).copied() == Some(u32::from(b't'));
                self.emit(Instr::LoadBool { dst: d, flag }, sp)
            }
            NodeKind::ThisExpression => {
                let b = self.res(n);
                self.read_this(b, d, sp)
            }
            NodeKind::IdentifierReference => self.read_ident(n, d),
            k if scope::is_fexpr_kind(k) => self.make_closure(n, d, FunctionKind::Normal),
            k if scope::is_arrow_kind(k) => self.make_closure(n, d, FunctionKind::Arrow),
            NodeKind::AwaitExpression => {
                // §15.8.5† AwaitExpression evaluation: "Return ? Await(value)".
                let m = self.mark();
                let arg = self.child(nd, 0)?;
                let v = self.expr_any(arg)?;
                self.emit_await(v, d, sp)?;
                self.release(m);
                Ok(())
            }
            NodeKind::YieldExpression => self.yield_expr(nd, d, sp),
            NodeKind::ImportMeta => self.emit(Instr::ImportMeta { dst: d }, sp),
            NodeKind::ImportCall => {
                // EvaluateImportCall (§13.3.10.1†): the specifier, then the
                // options (undefined when absent), then the op.
                let m = self.mark();
                let (spec, opts) = (self.child(nd, 0)?, self.child(nd, 1)?);
                let (sr, or) = (self.alloc()?, self.alloc()?);
                self.expr_to(spec, Some(sr), true)?;
                if self.node(opts)?.kind == NodeKind::Absent {
                    self.emit(Instr::LoadUndefined { dst: or }, sp)?;
                } else {
                    self.expr_to(opts, Some(or), true)?;
                }
                self.emit(
                    Instr::ImportCall {
                        dst: d,
                        specifier: sr,
                        options: or,
                    },
                    sp,
                )?;
                self.release(m);
                Ok(())
            }
            NodeKind::MemberExpression => {
                let (obj, prop) = (self.child(nd, 0)?, self.child(nd, 1)?);
                let o = self.operand(obj, &[prop])?;
                let key = self.property(nd, prop)?;
                self.load_prop(d, o, &key, sp)
            }
            NodeKind::SuperProperty => {
                let (o, key) = self.place(n, &[])?;
                self.load_prop(d, o, &key, sp)
            }
            NodeKind::SuperCall => self.super_call(n, nd, d, sp),
            NodeKind::NewTarget => {
                let b = self.res(n);
                if b == NONE {
                    self.emit(Instr::GetNewTarget { dst: d }, sp)
                } else {
                    self.read_binding(b, nd.start, d, sp)
                }
            }
            NodeKind::TemplateLiteral => self.template_literal(nd, d, sp),
            NodeKind::TaggedTemplate => self.tagged_template(nd, d, sp),
            NodeKind::OptionalExpression => self.optional_chain(n, d, None, sp),
            NodeKind::ClassExpression => self.class_definition(n, d),
            NodeKind::CallExpression => self.call(nd, d, sp),
            NodeKind::NewExpression => self.new_expr(nd, d, sp),
            NodeKind::UnaryExpression => self.unary(nd, d, sp),
            NodeKind::LogicalANDExpression
            | NodeKind::LogicalORExpression
            | NodeKind::CoalesceExpression => {
                let (l, r) = (self.child(nd, 0)?, self.child(nd, 1)?);
                let end = self.label();
                self.expr_to(l, Some(d), true)?;
                match nd.kind {
                    NodeKind::LogicalANDExpression => self.jump_if_false(d, end, sp)?,
                    NodeKind::LogicalORExpression => self.jump_if_true(d, end, sp)?,
                    _ => {
                        let target = Self::label_id(end)?;
                        self.emit(Instr::JumpIfNotNullish { src: d, target }, sp)?;
                    }
                }
                self.expr_to(r, Some(d), true)?;
                self.bind(end)
            }
            NodeKind::ConditionalExpression => {
                let (t, a, b) = (self.child(nd, 0)?, self.child(nd, 1)?, self.child(nd, 2)?);
                let else_l = self.label();
                let end = self.label();
                let m = self.mark();
                let c = self.expr_any(t)?;
                self.jump_if_false(c, else_l, self.sp(t))?;
                self.release(m);
                self.expr_to(a, Some(d), true)?;
                self.jump(end, sp)?;
                self.bind(else_l)?;
                self.expr_to(b, Some(d), true)?;
                self.bind(end)
            }
            NodeKind::ArrayLiteral => self.array_literal(nd, d, sp),
            NodeKind::ObjectLiteral => self.object_literal(nd, d, sp),
            NodeKind::ExponentiationExpression
            | NodeKind::MultiplicativeExpression
            | NodeKind::AdditiveExpression
            | NodeKind::ShiftExpression
            | NodeKind::RelationalExpression
            | NodeKind::EqualityExpression
            | NodeKind::BitwiseANDExpression
            | NodeKind::BitwiseXORExpression
            | NodeKind::BitwiseORExpression => {
                let (l, r) = (self.child(nd, 0)?, self.child(nd, 1)?);
                let m = self.mark();
                let a = self.operand(l, &[r])?;
                let b = self.expr_any(r)?;
                let ins = binary_instr(nd.kind, nd.op, d, a, b)
                    .ok_or(CompileError::Internal("unknown binary operator"))?;
                self.emit(ins, sp)?;
                self.release(m);
                Ok(())
            }
            _ => Err(CompileError::Internal("unexpected expression kind")),
        }
    }

    /// The property of a member expression `nd` whose property child is `prop`.
    fn property(&mut self, nd: &Node, prop: u32) -> R<Prop> {
        match nd.op {
            AOp::Dot => {
                let pn = self.node(prop)?;
                let units = literal::name_units_at(self.src, pn.start)?;
                Ok(Prop::Named(self.konst(Const::String(units))?))
            }
            AOp::Bracket => Ok(Prop::Computed(self.expr_any(prop)?)),
            AOp::PrivateDot | AOp::ChainPrivateDot => {
                let r = self.alloc()?;
                self.read_private_name(prop, r)?;
                Ok(Prop::Private(r))
            }
            _ => Err(CompileError::Internal("unknown member access")),
        }
    }

    fn unary(&mut self, nd: &Node, d: Reg, sp: Span) -> R<()> {
        let operand = self.child(nd, 0)?;
        let m = self.mark();
        match nd.op {
            AOp::Minus => {
                let on = self.node(operand)?;
                if on.kind == NodeKind::NumericLiteral {
                    return self.load_number(d, on, true, sp);
                }
                let r = self.expr_any(operand)?;
                self.emit(Instr::Neg { dst: d, src: r }, sp)?;
            }
            AOp::Plus => {
                // §13.5.4.1†: "Return ? ToNumber(? GetValue(expr))".
                let r = self.expr_any(operand)?;
                self.emit(Instr::ToNumber { dst: d, src: r }, sp)?;
            }
            AOp::BitNot => {
                let r = self.expr_any(operand)?;
                self.emit(Instr::BitNot { dst: d, src: r }, sp)?;
            }
            AOp::LogicalNot => {
                let r = self.expr_any(operand)?;
                self.emit(Instr::Not { dst: d, src: r }, sp)?;
            }
            AOp::Void => {
                self.expr_to(operand, None, true)?;
                self.emit(Instr::LoadUndefined { dst: d }, sp)?;
            }
            AOp::Typeof => {
                let inner = self.unparen(operand)?;
                let is_ident = self.node(inner)?.kind == NodeKind::IdentifierReference;
                if is_ident && !self.ident_dyn(inner)?.is_empty() {
                    // The reference is resolved first; a name that no `with`
                    // object or eval variable has is the static case below.
                    let m = self.mark();
                    let t = self.alloc()?;
                    let h = self.resolve_dyn(inner, None)?;
                    let (st, end) = (self.label(), self.label());
                    let target = Self::label_id(st)?;
                    let h = h.ok_or(CompileError::Internal("dynamic reference lost"))?;
                    self.emit(Instr::JumpIfUndefined { src: h, target }, sp)?;
                    let name = self.name_of(inner);
                    let key = self.konst(Const::String(self.name_units(name)?))?;
                    self.emit(
                        Instr::WithGet {
                            dst: t,
                            obj: h,
                            key,
                            strict: self.f.strict,
                        },
                        sp,
                    )?;
                    self.jump(end, sp)?;
                    self.bind(st)?;
                    if self.res(inner) == NONE {
                        self.emit(Instr::GetGlobalOrUndefined { dst: t, key }, sp)?;
                    } else {
                        self.read_ident_static(inner, t)?;
                    }
                    self.bind(end)?;
                    self.emit(Instr::TypeOf { dst: d, src: t }, sp)?;
                    self.release(m);
                } else if is_ident && self.res(inner) == NONE {
                    // §13.5.3.1 step 2.a: `typeof` of an unresolvable reference is
                    // "undefined", and GetGlobal throws for one; step 3 is
                    // GetValue otherwise.
                    let name = self.name_of(inner);
                    let key = self.konst(Const::String(self.name_units(name)?))?;
                    let m = self.mark();
                    let t = self.alloc()?;
                    self.emit(Instr::GetGlobalOrUndefined { dst: t, key }, self.sp(inner))?;
                    self.emit(Instr::TypeOf { dst: d, src: t }, sp)?;
                    self.release(m);
                } else {
                    let r = self.expr_any(operand)?;
                    self.emit(Instr::TypeOf { dst: d, src: r }, sp)?;
                }
            }
            AOp::Delete => self.delete_expr(operand, d, sp)?,
            _ => return Err(CompileError::Internal("unknown unary operator")),
        }
        self.release(m);
        Ok(())
    }

    // ------------------------------------------------------------------
    // Assignment and update
    // ------------------------------------------------------------------

    /// §13.15.2 AssignmentExpression evaluation, for a reference target.
    fn assignment(&mut self, n: u32, nd: &Node, dst: Option<Reg>) -> R<()> {
        let (target, value) = (self.child(nd, 0)?, self.child(nd, 1)?);
        let t = self.unparen(target)?;
        let tn = self.node(t)?;
        let sp = self.sp(n);
        let m = self.mark();
        // The register that ends up holding the assigned value.
        let result: Reg;
        match tn.kind {
            NodeKind::IdentifierReference => {
                // §13.15.2 step 1.a: the reference is resolved (ResolveBinding
                // §9.4.2†, which a `with` object or eval variable object can answer)
                // before the right side is evaluated.
                let dynh = self.resolve_dyn(t, None)?;
                // §13.15.2 steps 1.c, 5.d, 6.d: NamedEvaluation of an anonymous
                // function definition on the right of `=`, `&&=`, `||=`, `??=`.
                if nd.op == AOp::Assign || Self::logical_assign(nd.op).is_some() {
                    self.named_ident(value, t)?;
                }
                if nd.op == AOp::Assign {
                    if let Some(r) = self.simple_local(t)? {
                        self.expr_to(value, Some(r), false)?;
                        result = r;
                    } else {
                        let v = self.alloc()?;
                        self.expr_to(value, Some(v), true)?;
                        self.write_ident_h(t, v, dynh)?;
                        result = v;
                    }
                } else if let Some(short) = Self::logical_assign(nd.op) {
                    let cur = self.alloc()?;
                    self.read_ident_h(t, cur, dynh)?;
                    let end = self.label();
                    self.short_circuit(short, cur, end, sp)?;
                    self.expr_to(value, Some(cur), true)?;
                    self.write_ident_h(t, cur, dynh)?;
                    self.bind(end)?;
                    result = cur;
                } else {
                    // §13.15.2 step 3: the old value is read before the right side.
                    let local = self.simple_local(t)?;
                    let a = match local {
                        Some(r) => {
                            if self
                                .an
                                .contains_assign
                                .get(value as usize)
                                .copied()
                                .unwrap_or(false)
                            {
                                let c = self.alloc()?;
                                self.emit(Instr::Move { dst: c, src: r }, sp)?;
                                c
                            } else {
                                r
                            }
                        }
                        None => {
                            let c = self.alloc()?;
                            self.read_ident_h(t, c, dynh)?;
                            c
                        }
                    };
                    let b = self.expr_any(value)?;
                    let out = match local {
                        Some(r) => r,
                        None => self.alloc()?,
                    };
                    let ins = binary_instr(NodeKind::Script, nd.op, out, a, b)
                        .ok_or(CompileError::Internal("unknown compound assignment"))?;
                    self.emit(ins, sp)?;
                    if local.is_none() {
                        self.write_ident_h(t, out, dynh)?;
                    }
                    result = out;
                }
            }
            NodeKind::ObjectAssignmentPattern | NodeKind::ArrayAssignmentPattern
                if nd.op == AOp::Assign =>
            {
                // §13.15.2 step 1.a: destructuring assignment; the value of the
                // expression is the right side's.
                let v = self.alloc()?;
                self.expr_to(value, Some(v), true)?;
                self.destructure(t, v, patterns::Mode::Write)?;
                result = v;
            }
            NodeKind::MemberExpression | NodeKind::SuperProperty => {
                let (o, key) = self.place(t, &[value])?;
                if nd.op == AOp::Assign {
                    let v = self.alloc()?;
                    self.expr_to(value, Some(v), true)?;
                    self.store_prop(o, &key, v, sp)?;
                    result = v;
                } else if let Some(short) = Self::logical_assign(nd.op) {
                    let cur = self.alloc()?;
                    self.load_prop(cur, o, &key, sp)?;
                    let end = self.label();
                    self.short_circuit(short, cur, end, sp)?;
                    self.expr_to(value, Some(cur), true)?;
                    self.store_prop(o, &key, cur, sp)?;
                    self.bind(end)?;
                    result = cur;
                } else {
                    let cur = self.alloc()?;
                    self.load_prop(cur, o, &key, sp)?;
                    let b = self.expr_any(value)?;
                    let out = self.alloc()?;
                    let ins = binary_instr(NodeKind::Script, nd.op, out, cur, b)
                        .ok_or(CompileError::Internal("unknown compound assignment"))?;
                    self.emit(ins, sp)?;
                    self.store_prop(o, &key, out, sp)?;
                    result = out;
                }
            }
            _ => return self.not_yet("assignment to this kind of target", t),
        }
        if let Some(d) = dst
            && d != result
        {
            self.emit(
                Instr::Move {
                    dst: d,
                    src: result,
                },
                sp,
            )?;
        }
        self.release(m);
        Ok(())
    }

    /// For `&&=`, `||=` and `??=` (§13.15.2 step 4 to 6), how to skip the
    /// assignment.
    fn logical_assign(op: AOp) -> Option<AOp> {
        match op {
            AOp::LogicalAndAssign | AOp::LogicalOrAssign | AOp::CoalesceAssign => Some(op),
            _ => None,
        }
    }

    /// Jumps to `end` if the logical assignment `op` does not assign, given
    /// the current value in `cur`.
    fn short_circuit(&mut self, op: AOp, cur: Reg, end: usize, sp: Span) -> R<()> {
        match op {
            AOp::LogicalAndAssign => self.jump_if_false(cur, end, sp),
            AOp::LogicalOrAssign => self.jump_if_true(cur, end, sp),
            _ => {
                let target = Self::label_id(end)?;
                self.emit(Instr::JumpIfNotNullish { src: cur, target }, sp)
            }
        }
    }

    fn load_prop(&mut self, dst: Reg, obj: Reg, key: &Prop, sp: Span) -> R<()> {
        match *key {
            Prop::Named(key) => {
                let ic = self.ic();
                self.emit(Instr::GetProp { dst, obj, key, ic }, sp)
            }
            Prop::Computed(idx) => self.emit(Instr::GetElem { dst, obj, idx }, sp),
            Prop::Private(name) => self.emit(Instr::GetPrivate { dst, obj, name }, sp),
            Prop::Super { base, key, this } => self.emit(
                Instr::GetSuper {
                    dst,
                    base,
                    key,
                    this,
                },
                sp,
            ),
        }
    }

    fn store_prop(&mut self, obj: Reg, key: &Prop, val: Reg, sp: Span) -> R<()> {
        match *key {
            Prop::Named(key) => {
                let ic = self.ic();
                self.emit(Instr::SetProp { obj, key, val, ic }, sp)
            }
            Prop::Computed(idx) => self.emit(Instr::SetElem { obj, idx, val }, sp),
            Prop::Private(name) => self.emit(Instr::SetPrivate { obj, name, val }, sp),
            Prop::Super { base, key, this } => self.emit(
                Instr::SetSuper {
                    base,
                    key,
                    val,
                    this,
                },
                sp,
            ),
        }
    }

    /// §13.4 update expressions: ToNumeric of the old value, then `Inc` or
    /// `Dec`; the result is the new value for a prefix operator and the
    /// numeric old value for a postfix one.
    fn update(&mut self, n: u32, nd: &Node, dst: Option<Reg>) -> R<()> {
        let operand = self.child(nd, 0)?;
        let t = self.unparen(operand)?;
        let tn = self.node(t)?;
        let sp = self.sp(n);
        let m = self.mark();
        let prefix = matches!(nd.op, AOp::PrefixIncrement | AOp::PrefixDecrement);
        let inc = matches!(nd.op, AOp::PrefixIncrement | AOp::PostfixIncrement);
        let step = |dst: Reg, src: Reg| {
            if inc {
                Instr::Inc { dst, src }
            } else {
                Instr::Dec { dst, src }
            }
        };
        let wanted_old = !prefix && dst.is_some();
        let result: Reg;
        match tn.kind {
            NodeKind::IdentifierReference => {
                if let Some(r) = self.simple_local(t)? {
                    if wanted_old {
                        let old = self.alloc()?;
                        self.emit(Instr::ToNumeric { dst: old, src: r }, sp)?;
                        self.emit(step(r, old), sp)?;
                        result = old;
                    } else {
                        self.emit(step(r, r), sp)?;
                        result = r;
                    }
                } else {
                    // §13.4.2.1† step 1 (and the like): the reference is resolved
                    // once, then read and written.
                    let dynh = self.resolve_dyn(t, None)?;
                    let cur = self.alloc()?;
                    self.read_ident_h(t, cur, dynh)?;
                    let (old, new) = self.step_values(cur, wanted_old, &step, sp)?;
                    self.write_ident_h(t, new, dynh)?;
                    result = if prefix { new } else { old };
                }
            }
            NodeKind::MemberExpression | NodeKind::SuperProperty => {
                let (o, key) = self.place(t, &[])?;
                let cur = self.alloc()?;
                self.load_prop(cur, o, &key, sp)?;
                let (old, new) = self.step_values(cur, wanted_old, &step, sp)?;
                self.store_prop(o, &key, new, sp)?;
                result = if prefix { new } else { old };
            }
            _ => return self.not_yet("update of this kind of target", t),
        }
        if let Some(d) = dst
            && d != result
        {
            self.emit(
                Instr::Move {
                    dst: d,
                    src: result,
                },
                sp,
            )?;
        }
        self.release(m);
        Ok(())
    }

    /// The numeric old value (only if `wanted_old`, else `cur`) and the new
    /// value, as registers.
    fn step_values(
        &mut self,
        cur: Reg,
        wanted_old: bool,
        step: &dyn Fn(Reg, Reg) -> Instr,
        sp: Span,
    ) -> R<(Reg, Reg)> {
        let old = if wanted_old {
            let o = self.alloc()?;
            self.emit(Instr::ToNumeric { dst: o, src: cur }, sp)?;
            o
        } else {
            cur
        };
        let new = self.alloc()?;
        self.emit(step(new, old), sp)?;
        Ok((old, new))
    }
}
