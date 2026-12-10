//! A page with its platform (phase-7.md items 7.12, 7.15 and 7.17): the
//! parsed document handed over by the renderer, its scripts run through
//! HTML's script processing ([`super`]), over the generated WebIDL bindings
//! ([`crate::page`]), with the event loop (HTML §8.1.7†) that gives scripts
//! their timers, tasks and microtasks.
//!
//! What this adds to the bindings, as natives installed on the realm after
//! them (the generated traits have not got these members yet): the HTML
//! members of `Window` (`setTimeout`, `setInterval`, `clearTimeout`,
//! `clearInterval`, `queueMicrotask`, `requestAnimationFrame`,
//! `cancelAnimationFrame`), `performance.now()`, `localStorage`, `fetch()`
//! and `XMLHttpRequest` (with `Headers` and `Response`, [`super::fetch`]),
//! and the
//! members of `Document` that HTML adds (`write`, `writeln`, `open`, `close`,
//! `cookie`, `readyState`, `currentScript`).
//!
//! Modelling choices (each listed):
//! - **Two ways in.** [`Page::for_input`] parses the document as it runs:
//!   the parser lends the tree to the page (`clazel-treebuilder`'s
//!   `Incremental::lend`) and takes it back, checked, for each run of the
//!   tokenizer (`parser::pump`), so a script sees the part built so far,
//!   the parser pauses for a parser-blocking script, and `document.write`
//!   inserts at the insertion point. [`Page::for_document`] takes a tree
//!   the renderer parsed whole, and reaches its `script` elements in tree
//!   order as the parser would, with the same processing model; there a
//!   script sees the whole tree, and `document.write` is reported and does
//!   nothing (`parser::walk` says why). `Page::new` is the incremental
//!   page with no bindings.
//! - **Scripts that scripts insert run** ("prepare the script element"
//!   from the script element's post-connection steps, children changed
//!   steps and `src` steps): the page's tree operations note the script
//!   elements, and the native function that changed the tree prepares them
//!   before it returns (`element::run_connected`). SVG `script` elements
//!   do not run.
//! - **Time is the page's clock.** The event loop takes the time from the
//!   embedder's [`Clock`](super::time::Clock) in whole milliseconds; the
//!   embedder asks for the next time anything is due
//!   ([`Page::next_wake_ms`]) and runs the loop when that time comes
//!   ([`Page::run_event_loop`]).
//! - **Rendering.** `requestAnimationFrame` callbacks run in
//!   [`Page::update_the_rendering`], which the embedder calls when it is
//!   about to paint; style and layout are the embedder's.
//! - **One microtask queue.** HTML's event loop has one microtask queue;
//!   here it is the engine's job queue, which holds the promise reactions,
//!   `queueMicrotask`'s callbacks and the mutation observer microtask
//!   (`Host::take_queued_jobs`) in the order they were queued. The
//!   checkpoint runs it until it is empty, reporting what a job throws.
//! - **Handlers are strings or functions.** A string handler is compiled
//!   and run as a classic script when its timer fires.
//! - **Events** the page fires ([`FiredEvent`]) are dispatched to the
//!   listeners the bindings keep (`addEventListener`), in order, after the
//!   step that fired them; `on*` handler attributes are not implemented.

use clazel_dom::exec::Arena;
use clazel_encoding::labels::spec::Encoding;
use clazel_js::{
    Args, Callable, Config, Error, ErrorKind, Handle, Key, Limits, Local, PropertyDescriptor,
    Realm, RealmOptions, Result, Runtime, Scope, Source,
};
use clazel_treebuilder::exec::incremental::Incremental;
use clazel_webidl::generated::bindings::InterfaceId;

use super::dom;
use super::element::report;
use super::state::{Bindings, Doc, EventTarget, PageState, Walk, state};
use super::time::{Clock, performance_now_ms};
use super::{Page, Readiness};
use crate::event_loop::{CallbackId, EventLoop, Host as LoopHostTrait, LimitError, TimerCall};
use crate::events::TargetId;
use crate::page::{self, PageHooks};

/// What a timer, task, microtask or animation frame runs.
#[derive(Clone)]
pub(crate) enum Callback {
    /// A function and the arguments after the delay (`setTimeout`'s).
    Function {
        /// The function.
        function: Handle,
        /// Its arguments.
        args: Vec<Handle>,
    },
    /// A string handler: a classic script, compiled when it runs.
    Code(String),
    /// The task of the oldest queued network event of `fetch()` or an
    /// `XMLHttpRequest` (item 7.16, [`super::fetch::network_task`]).
    Network,
}

/// How a document-with-bindings page is made ([`Page::for_document`]).
pub struct DocumentOptions {
    /// The document's URL, serialized.
    pub url: String,
    /// The encoding the document was decoded with.
    pub encoding: Encoding,
    /// The engine's limits.
    pub limits: Limits,
    /// The monotonic clock `performance.now()` and the event loop read.
    pub clock: Box<dyn Clock>,
    /// What the page asks of the renderer: navigation, history, `console`,
    /// cookies and storage.
    pub hooks: Box<dyn PageHooks>,
}

/// The most iterations of the loop one call of [`Page::run_event_loop`]
/// runs: a page that keeps queueing tasks at the same instant cannot hold
/// the renderer.
const MAX_ITERATIONS: usize = 100_000;

impl Page {
    /// A page for a document the renderer has parsed (with the scripting
    /// flag on): the bindings, `console`, the timers and the rest are
    /// installed when something first needs them (`ensure_bindings`), and
    /// nothing runs until [`Page::run`].
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn for_document(options: DocumentOptions, arena: Arena) -> Result<Page> {
        let order = script_elements(&arena);
        Page::bound(
            options,
            arena,
            Doc::Done,
            false,
            Some(Walk { order, next: 0 }),
        )
    }

    /// A page for the document whose decoded text is `input` (code points),
    /// parsed as it is run, with the scripting flag on: its scripts run as
    /// the parser reaches them (HTML §13.2.6.4.8† "an end tag whose tag name
    /// is "script""), the parser pausing for a parser-blocking script, and
    /// `document.write` inserts into the input stream at the insertion point
    /// (HTML §8.4.3†). The parser lends the tree to the page, so the bindings
    /// see the part built so far, and takes it back for each run of the
    /// tokenizer (`parser::pump`). `tentative` is the encoding's confidence
    /// (a `<meta charset>` may then ask to decode again:
    /// [`Progress::Reparse`](super::Progress::Reparse)). Nothing runs until
    /// [`Page::run`].
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn for_input(options: DocumentOptions, input: &[u32], tentative: bool) -> Result<Page> {
        let parser = Incremental::new(dom::cps(&options.url), true, tentative, input, true);
        let (parser, arena) = parser.lend();
        Page::bound(
            options,
            arena,
            Doc::Parsing(Box::new(parser)),
            tentative,
            None,
        )
    }

    /// [`Page::for_input`] for a document whose response is still arriving
    /// (phase-7.md item 7.17): the input stream starts empty and without
    /// the explicit "EOF" character; [`Page::append_input`] adds each piece
    /// of the decoded response to its end and runs the page on, and
    /// [`Page::end_input`] puts the explicit "EOF" character after the last
    /// one. Scripts run as the parser reaches them, before the rest has
    /// arrived (`clazel-treebuilder`'s `Incremental::append` says how far
    /// the tokenizer reads into what has arrived). Nothing runs until
    /// [`Page::run`] or the first piece.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn for_stream(options: DocumentOptions, tentative: bool) -> Result<Page> {
        let parser = Incremental::new(dom::cps(&options.url), true, tentative, &[], false);
        let (parser, arena) = parser.lend();
        Page::bound(
            options,
            arena,
            Doc::Parsing(Box::new(parser)),
            tentative,
            None,
        )
    }

    /// The next piece of the document's response, decoded (code points), at
    /// the end of the input stream of a [`Page::for_stream`] page; then the
    /// page runs as far as it can (as [`Page::run`]). Ignored once the
    /// document's parser is gone (stopped, aborted, or replaced by a
    /// script-created parser: `document.open`'s "abort" discards "any
    /// future content that would have been added").
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn append_input(&mut self, input: &[u32]) -> Result<super::Progress> {
        self.rt.scope(|scope| {
            let st = state(scope)?;
            if !st.script_created
                && let Some(parser) = st.doc.parser()
            {
                parser.append(input);
            }
            super::advance(scope)
        })
    }

    /// The document's response has ended: the explicit "EOF" character goes
    /// at the end of the input stream of a [`Page::for_stream`] page, and
    /// the page runs on (as [`Page::run`]). Ignored, as
    /// [`Page::append_input`] is, once the document's parser is gone.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn end_input(&mut self) -> Result<super::Progress> {
        self.rt.scope(|scope| {
            let st = state(scope)?;
            if !st.script_created
                && let Some(parser) = st.doc.parser()
            {
                parser.close();
            }
            super::advance(scope)
        })
    }

    /// The bound page over `arena`, with `doc` as its parser.
    fn bound(
        options: DocumentOptions,
        arena: Arena,
        doc: Doc,
        tentative: bool,
        walk: Option<Walk>,
    ) -> Result<Page> {
        let DocumentOptions {
            url,
            encoding,
            limits,
            mut clock,
            hooks,
        } = options;
        let time_origin_us = clock.now_us();
        let mut st = PageState::new(doc, encoding, tentative, clock, time_origin_us);
        st.bound = true;
        // A document parsed before its scripts ran: its script elements are
        // all the parser's (a script that moves one before the walk reaches
        // it does not prepare it, as it would not a parser-inserted one).
        if let Some(w) = &walk {
            for &el in &w.order {
                st.scripts
                    .insert(el, super::element::ScriptElement::parser_created());
            }
        }
        st.walk = walk;
        let mut host = page::Page::new(arena, &url, hooks);
        host.script = Some(Box::new(st));
        let mut rt = Runtime::new(Config::new(limits), host)?;
        let realm = rt.scope(|scope| -> Result<Realm> {
            let realm = scope.create_realm(RealmOptions::default())?;
            state(scope)?.realm = Some(realm.clone());
            // The bindings themselves wait for the first thing that needs
            // them (`ensure_bindings`).
            // Item 7.14: the parser-made `on*` content attributes are event
            // handlers from the start, in tree order.
            page::handlers::scan(scope.host_mut::<page::Page>()?);
            Ok(realm)
        })?;
        Ok(Page { rt, realm })
    }

    /// Whether the realm has its bindings yet: false until something needs
    /// them (`ensure_bindings` lists what does), so false for as long as a
    /// document with no script is only shown and clicked on. An embedder
    /// can use it to tell whether a page has run any script machinery; it
    /// never installs them itself.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn bindings_installed(&mut self) -> Result<bool> {
        self.rt
            .scope(|scope| Ok(state(scope)?.bindings == Bindings::Installed))
    }

    /// Runs `source` as a classic script named `name` in the page's realm
    /// (an uncaught exception is reported, as for any script), then the
    /// microtask checkpoint and the events it fired.
    ///
    /// # Errors
    /// An error that stops the page (termination, out of memory).
    pub fn run_source(&mut self, name: &str, source: &str) -> Result<()> {
        self.rt.scope(|scope| {
            let base = dom::serialize_or_empty(super::state::arena(scope)?);
            let cps = dom::cps(source);
            let script = super::element::create_classic_script(scope, &cps, name.to_owned(), base)?;
            super::element::run_classic_script(scope, &script)?;
            flush_events(scope)
        })
    }

    /// The page clock's reading, in whole milliseconds.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn now_ms(&mut self) -> Result<u64> {
        self.rt.scope(now_ms)
    }

    /// Holds the page's event loop to `limits`: pending timers, queued tasks
    /// and queued microtasks (phase-7.md 7.19, the embedder's choice). Past
    /// `max_timers`, `setTimeout` and `setInterval` throw a `RangeError`; past
    /// `max_microtasks`, `queueMicrotask` does. A page starts with
    /// [`crate::event_loop::Limits::default`].
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn set_event_loop_limits(&mut self, limits: crate::event_loop::Limits) -> Result<()> {
        self.rt.scope(|scope| {
            state(scope)?.event_loop.set_limits(limits);
            Ok(())
        })
    }

    /// Runs the event loop at the page clock's time until no task or
    /// microtask is queued and no timer is due. Returns the iterations run.
    ///
    /// # Errors
    /// An error that stops the page (termination, out of memory).
    pub fn run_event_loop(&mut self) -> Result<usize> {
        let (now, mut lp) = self.rt.scope(|scope| {
            let now = now_ms(scope)?;
            Ok((now, core::mem::take(&mut state(scope)?.event_loop)))
        })?;
        let mut host = LoopHost {
            rt: &mut self.rt,
            error: None,
        };
        let n = lp.run_until_idle(&mut host, now, MAX_ITERATIONS);
        let error = host.error.take();
        self.rt.scope(|scope| {
            state(scope)?.event_loop = lp;
            Ok(())
        })?;
        if let Some(e) = error {
            return Err(e);
        }
        self.rt.scope(flush_events)?;
        Ok(n)
    }

    /// The page clock's time, in milliseconds, at which a timer is next due,
    /// or `None` if no timer is waiting. A task or microtask already queued
    /// is due now.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn next_wake_ms(&mut self) -> Result<Option<u64>> {
        self.rt
            .scope(|scope| Ok(state(scope)?.event_loop.next_wake()))
    }

    /// HTML §8.1.7† "update the rendering", the part scripts see: the
    /// `requestAnimationFrame` callbacks registered so far run, each with
    /// the time. Returns whether any ran.
    ///
    /// # Errors
    /// An error that stops the page.
    pub fn update_the_rendering(&mut self) -> Result<bool> {
        self.rt.scope(|scope| {
            let list = core::mem::take(&mut state(scope)?.animation_callbacks);
            if list.is_empty() {
                return Ok(false);
            }
            let stamp = performance_ms(scope)?;
            for (_, id) in list {
                let st = state(scope)?;
                let Some(cb) = st.callbacks.remove(&id) else {
                    continue;
                };
                run_callback(scope, cb, Some(stamp))?;
            }
            flush_events(scope)?;
            Ok(true)
        })
    }

    /// Whether a `requestAnimationFrame` callback is waiting for the next
    /// rendering update.
    ///
    /// # Errors
    /// What `clazel-js` returns.
    pub fn wants_animation_frame(&mut self) -> Result<bool> {
        self.rt
            .scope(|scope| Ok(!state(scope)?.animation_callbacks.is_empty()))
    }
}

/// The script elements of `arena`, in tree order.
fn script_elements(arena: &Arena) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack: Vec<usize> = vec![0];
    // Each node is pushed once: a tree has at most `len` of them.
    let mut budget = arena.len().saturating_mul(2).saturating_add(1);
    while let Some(id) = stack.pop() {
        if budget == 0 {
            break;
        }
        budget = budget.saturating_sub(1);
        if !dom::exists(arena, id) {
            continue;
        }
        if dom::html_element(arena, id, "script").is_some() {
            out.push(id);
        }
        stack.extend(arena.children(id).iter().rev());
    }
    out
}

/// The page clock, in whole milliseconds.
fn now_ms(scope: &mut Scope<'_>) -> Result<u64> {
    let st = state(scope)?;
    Ok(st.clock.now_us().checked_div(1000).unwrap_or(0))
}

/// `performance.now()`'s value.
fn performance_ms(scope: &mut Scope<'_>) -> Result<f64> {
    let st = state(scope)?;
    let now = st.clock.now_us();
    Ok(performance_now_ms(st.time_origin_us, now))
}

// ---- The loop's host --------------------------------------------------------

/// Swaps the page's loop with the one the loop's processing model is
/// running (`run_until_idle` has it out of the page), for the length of `f`:
/// natives that `f` runs queue into the real loop.
fn with_loop<R>(
    scope: &mut Scope<'_>,
    running: &mut EventLoop,
    f: impl FnOnce(&mut Scope<'_>) -> Result<R>,
) -> Result<R> {
    core::mem::swap(running, &mut state(scope)?.event_loop);
    let r = f(scope);
    if let Ok(st) = state(scope) {
        core::mem::swap(running, &mut st.event_loop);
    }
    r
}

/// The event loop's host for [`Page::run_event_loop`]: runs the callbacks
/// the page registered.
struct LoopHost<'r> {
    rt: &'r mut Runtime,
    error: Option<Error>,
}

impl LoopHost<'_> {
    fn run(&mut self, el: &mut EventLoop, callback: CallbackId, timer: Option<TimerCall>) {
        if self.error.is_some() {
            return;
        }
        let r = self.rt.scope(|scope| {
            with_loop(scope, el, |scope| {
                run_registered(scope, callback.0, timer.is_none_or(|t| !t.repeat))?;
                if let Some(t) = timer
                    && !t.repeat
                {
                    state(scope)?.timer_callbacks.remove(&t.id.get());
                }
                Ok(())
            })
        });
        if let Err(e) = r {
            self.error = Some(e);
        }
    }
}

impl LoopHostTrait for LoopHost<'_> {
    fn run_task(&mut self, event_loop: &mut EventLoop, callback: CallbackId) {
        self.run(event_loop, callback, None);
    }

    fn run_microtask(&mut self, event_loop: &mut EventLoop, callback: CallbackId) {
        self.run(event_loop, callback, None);
    }

    fn run_timer(&mut self, event_loop: &mut EventLoop, call: TimerCall) {
        self.run(event_loop, call.handler, Some(call));
    }
}

/// Runs the callback registered as `id`; `once` drops it first.
fn run_registered(scope: &mut Scope<'_>, id: u64, once: bool) -> Result<()> {
    let st = state(scope)?;
    let cb = if once {
        st.callbacks.remove(&id)
    } else {
        st.callbacks.get(&id).cloned()
    };
    match cb {
        Some(cb) => run_callback(scope, cb, None),
        None => Ok(()),
    }
}

/// HTML §8.1.4.? "invoke a callback" as the timers and animation frames do:
/// call it (a string handler runs as a script), report what it throws, and
/// "clean up after running a callback": a microtask checkpoint.
fn run_callback(scope: &mut Scope<'_>, cb: Callback, extra: Option<f64>) -> Result<()> {
    // A network task fires its own events and settles its own promises,
    // each followed by the microtask checkpoint.
    if let Callback::Network = cb {
        return super::fetch::network_task(scope);
    }
    state(scope)?.running = state(scope)?.running.saturating_add(1);
    let status = (|| -> Result<()> {
        match &cb {
            Callback::Function { function, args } => {
                let f = scope.local(function)?;
                let realm = super::state::realm(scope)?;
                let this = scope.global(&realm)?;
                let mut argv: Vec<Local<'_>> = Vec::new();
                if let Some(t) = extra {
                    argv.push(scope.number(t));
                }
                for a in args {
                    argv.push(scope.local(a)?);
                }
                scope.call(f, this, &argv).map(|_| ())
            }
            Callback::Code(source) => {
                let realm = super::state::realm(scope)?;
                scope
                    .eval_script(&realm, Source::new("a timer's handler", source))
                    .map(|_| ())
            }
            Callback::Network => Ok(()),
        }
    })();
    let st = state(scope)?;
    st.running = st.running.saturating_sub(1);
    match status {
        Ok(()) => {}
        Err(e @ (Error::Terminated | Error::OutOfMemory)) => return Err(e),
        Err(e) => report(scope, "", e)?,
    }
    super::element::clean_up_after_running_script(scope)
}

/// HTML §8.1.7.3† "perform a microtask checkpoint": "1. If the event loop's
/// performing a microtask checkpoint is true, then return. 2. Set ... to
/// true. 3. While the event loop's microtask queue is not empty: 1. Let
/// oldestMicrotask be the result of dequeuing from the event loop's
/// microtask queue. 2. Set the event loop's currently running task to
/// oldestMicrotask. 3. Run oldestMicrotask. ... 4. Set the event loop's
/// currently running task back to null. ... 8. Set the event loop's
/// performing a microtask checkpoint to false." The queue is the engine's
/// (module docs, "One microtask queue"); a job that throws is reported
/// (`queueMicrotask`'s "report the exception"; a promise job's exception
/// cannot escape it, its reaction catches it) and the next one runs. Steps
/// 4 to 6 (rejected promises notification, IndexedDB, ClearKeptObjects) are
/// not modelled. The page's `running` count must be zero (the caller
/// checks).
pub(crate) fn microtask_checkpoint(scope: &mut Scope<'_>) -> Result<()> {
    // 1. and 2.
    let st = state(scope)?;
    if st.performing_microtask_checkpoint {
        return Ok(());
    }
    st.performing_microtask_checkpoint = true;
    // 3.
    let r = loop {
        match scope.run_jobs() {
            Ok(_) => break Ok(()),
            Err(e @ (Error::Terminated | Error::OutOfMemory)) => break Err(e),
            Err(e) => {
                if let Err(e) = report(scope, "", e) {
                    break Err(e);
                }
            }
        }
    };
    // 8.
    state(scope)?.performing_microtask_checkpoint = false;
    r
}

// ---- Events -----------------------------------------------------------------

/// Dispatches the events the page fired since the last call, in order, to
/// the listeners the bindings keep (DOM §2.9† "dispatch"), each followed by
/// a microtask checkpoint. Does nothing for a page without bindings.
pub(crate) fn flush_events(scope: &mut Scope<'_>) -> Result<()> {
    let st = state(scope)?;
    if !st.bound || st.flushing {
        return Ok(());
    }
    st.flushing = true;
    let r = (|| -> Result<()> {
        loop {
            let st = state(scope)?;
            let Some(ev) = st.events.get(st.dispatched).cloned() else {
                return Ok(());
            };
            st.dispatched = st.dispatched.saturating_add(1);
            st.running = st.running.saturating_add(1);
            let target = match ev.target {
                EventTarget::Window => TargetId::Window,
                EventTarget::Document => TargetId::Node(0),
                EventTarget::Element(n) => TargetId::Node(n),
            };
            // DOMContentLoaded is the one of these that bubbles.
            let bubbles = ev.name == "DOMContentLoaded";
            let fired = page::event::fire_event(scope, target, ev.name, bubbles);
            let st = state(scope)?;
            st.running = st.running.saturating_sub(1);
            match fired {
                Ok(_) => {}
                Err(e @ (Error::Terminated | Error::OutOfMemory)) => return Err(e),
                Err(_) => {}
            }
            super::element::clean_up_after_running_script(scope)?;
        }
    })();
    if let Ok(st) = state(scope) {
        st.flushing = false;
    }
    r
}

// ---- The natives ------------------------------------------------------------

/// A `long` argument, ECMA-262 ToInt32.
fn to_int32(scope: &mut Scope<'_>, v: Local<'_>) -> Result<i32> {
    let n = scope.to_number(v)?;
    if !n.is_finite() {
        return Ok(0);
    }
    // Modulo 2^32, then the same bits as a signed value.
    let m = n.trunc().rem_euclid(4_294_967_296.0) as u64;
    let m = u32::try_from(m).unwrap_or(0);
    Ok(i32::from_ne_bytes(m.to_ne_bytes()))
}

/// The callback a `TimerHandler` argument makes.
fn timer_callback(scope: &mut Scope<'_>, args: &Args<'_>) -> Result<Callback> {
    let handler = args.get(0);
    if scope.is_callable(handler) {
        let function = scope.persist(handler);
        let mut rest = Vec::new();
        for i in 2..args.len() {
            let a = args.get(i);
            rest.push(scope.persist(a));
        }
        Ok(Callback::Function {
            function,
            args: rest,
        })
    } else {
        let s = scope.to_string(handler)?;
        Ok(Callback::Code(scope.string_to_string_lossy(s)?))
    }
}

/// `setTimeout` and `setInterval` (HTML §8.6†): "timer initialization
/// steps", returning the id.
fn set_timer(scope: &mut Scope<'_>, args: &Args<'_>, repeat: bool) -> Result<f64> {
    let cb = timer_callback(scope, args)?;
    let timeout = if args.len() > 1 {
        to_int32(scope, args.get(1))?
    } else {
        0
    };
    let now = now_ms(scope)?;
    let st = state(scope)?;
    let cid = st.next_callback;
    st.next_callback = st.next_callback.saturating_add(1);
    st.callbacks.insert(cid, cb);
    match st
        .event_loop
        .set_timer(CallbackId(cid), timeout, repeat, now)
    {
        Ok(id) => {
            st.timer_callbacks.insert(id.get(), cid);
            Ok(f64::from(id.get()))
        }
        Err(e) => {
            st.callbacks.remove(&cid);
            Err(scope.throw_error(ErrorKind::RangeError, &e.to_string()))
        }
    }
}

/// `clearTimeout` and `clearInterval`.
fn clear_timer(scope: &mut Scope<'_>, args: &Args<'_>) -> Result<()> {
    let id = if args.is_empty() {
        0
    } else {
        to_int32(scope, args.get(0))?
    };
    let st = state(scope)?;
    st.event_loop.clear_timer(id);
    if let Ok(id) = u32::try_from(id)
        && let Some(cid) = st.timer_callbacks.remove(&id)
    {
        st.callbacks.remove(&cid);
    }
    Ok(())
}

/// Installs the bindings of a [`Page::for_document`] page in its realm, the
/// first time something needs them: every exposed interface with
/// `DOMException` and the global object as the `Window`
/// (`clazel_webidl::generated::bindings::install`), `console`, and what this
/// module adds ([`install`]). Does nothing once that is done, and nothing
/// for a page without bindings ([`Page::new`], or `page::Page` used alone,
/// whose `into_runtime` installs them itself).
///
/// **Why later is the same as at once.** HTML makes the realm's global
/// object and its interfaces when the document's `Window` is made (HTML
/// §7.3.? "creating a new browsing context", step "create a new
/// realm"). Their only observers are scripts: source text compiled and run
/// in the realm, and the functions and objects such a script made or was
/// handed. So the bindings are installed before any source text is compiled
/// for the realm (classic and module scripts, `javascript:` URLs and timer
/// strings, all through `element::create_classic_script` or
/// `module::create_javascript_module_script`; event handler content
/// attributes, `page::handlers`), before a node's wrapper is made
/// (`globals::wrapper`), and before the embedder is handed the engine
/// ([`Page::runtime`]). A listener or a callback is a value some script
/// made, so one exists only after this ran. Everything else the page does
/// (firing events nothing listens to, activation behaviour, form controls,
/// focus) is Rust over the tree and needs no realm, so a document with no
/// script never pays for a thousand interface members. The installation
/// itself is unchanged, so the global object's own property keys are in the
/// same order.
///
/// The embedder can tell: the heap is charged when this runs
/// (`Runtime::heap_used`), and a failure (the heap limit) is reported by
/// the first script instead of [`Page::for_document`]; the page then runs
/// no script, as a page whose engine stopped.
///
/// # Errors
/// What installing returns; after a failure, `OutOfMemory` again if that
/// was it and `WrongType` otherwise.
pub(crate) fn ensure_bindings(scope: &mut Scope<'_>) -> Result<()> {
    let Some(st) = scope.host_mut::<page::Page>()?.script.as_deref_mut() else {
        return Ok(());
    };
    if !st.bound {
        return Ok(());
    }
    match st.bindings {
        Bindings::Installed => return Ok(()),
        Bindings::Failed(true) => return Err(Error::OutOfMemory),
        Bindings::Failed(false) => return Err(Error::WrongType("installed bindings")),
        Bindings::Pending => {}
    }
    let installed = (|| -> Result<()> {
        let realm = super::state::realm(scope)?;
        clazel_webidl::generated::bindings::install::<page::Page>(scope, &realm)?;
        page::console::install(scope, &realm)?;
        install(scope, &realm)
    })();
    state(scope)?.bindings = match &installed {
        Ok(()) => Bindings::Installed,
        Err(e) => Bindings::Failed(matches!(e, Error::OutOfMemory)),
    };
    installed
}

/// Installs what [`Page::for_document`] adds to the bindings (module docs).
fn install(scope: &mut Scope<'_>, realm: &Realm) -> Result<()> {
    let global = scope.global(realm)?;

    // Window: timers, microtasks, animation frames.
    scope.define_method(global, "setTimeout", 1, |scope, args| {
        let id = set_timer(scope, args, false)?;
        Ok(scope.number(id))
    })?;
    scope.define_method(global, "setInterval", 1, |scope, args| {
        let id = set_timer(scope, args, true)?;
        Ok(scope.number(id))
    })?;
    scope.define_method(global, "clearTimeout", 0, |scope, args| {
        clear_timer(scope, args)?;
        Ok(scope.undefined())
    })?;
    scope.define_method(global, "clearInterval", 0, |scope, args| {
        clear_timer(scope, args)?;
        Ok(scope.undefined())
    })?;
    scope.define_method(global, "queueMicrotask", 1, |scope, args| {
        let callback = args.get(0);
        if !scope.is_callable(callback) {
            return Err(scope.throw_error(
                ErrorKind::TypeError,
                "queueMicrotask's argument is not a function",
            ));
        }
        // HTML §8.1.7.1† "queue a microtask" on the event loop's one
        // microtask queue: the engine's job queue, where promise reactions
        // and mutation observer microtasks are too. "Invoke callback ... If
        // this throws an exception, report the exception": the checkpoint
        // reports what a job throws. The queue's length is capped (7.19,
        // `Limits::max_microtasks`), as the event loop's own queue is.
        let max = state(scope)?.event_loop.limits().max_microtasks;
        if scope.pending_jobs() >= max {
            let e = LimitError::TooManyMicrotasks;
            return Err(scope.throw_error(ErrorKind::RangeError, &e.to_string()));
        }
        scope.queue_job(callback, &[])?;
        Ok(scope.undefined())
    })?;
    scope.define_method(global, "requestAnimationFrame", 1, |scope, args| {
        let callback = args.get(0);
        if !scope.is_callable(callback) {
            return Err(scope.throw_error(
                ErrorKind::TypeError,
                "requestAnimationFrame's argument is not a function",
            ));
        }
        let function = scope.persist(callback);
        let st = state(scope)?;
        let cid = st.next_callback;
        st.next_callback = st.next_callback.saturating_add(1);
        st.callbacks.insert(
            cid,
            Callback::Function {
                function,
                args: Vec::new(),
            },
        );
        let handle = st.next_animation;
        st.next_animation = st.next_animation.saturating_add(1);
        st.animation_callbacks.insert(handle, cid);
        Ok(scope.number(f64::from(handle)))
    })?;
    scope.define_method(global, "cancelAnimationFrame", 1, |scope, args| {
        let n = scope.to_number(args.get(0))?;
        let st = state(scope)?;
        if n.is_finite()
            && n >= 0.0
            && let Some(cid) = st.animation_callbacks.remove(&(n as u32))
        {
            st.callbacks.remove(&cid);
        }
        Ok(scope.undefined())
    })?;

    // performance.now()
    let performance = scope.new_object()?;
    scope.define_method(performance, "now", 0, |scope, _args| {
        let ms = performance_ms(scope)?;
        Ok(scope.number(ms))
    })?;
    scope.set(global, Key::from("performance"), performance)?;

    install_local_storage(scope, global)?;
    install_window_event(scope, global)?;
    // `fetch()`, `Headers`, `Response`, `XMLHttpRequest` (item 7.16).
    super::fetch::install(scope, global)?;
    install_document(scope)
}

/// `localStorage` (HTML §12.2.1†): the methods and `length`, over the page's
/// hooks (the renderer sends the kernel's `Storage*` messages). Named
/// property access (`localStorage.key = v`) is not implemented.
/// DOM §2.10† `window.event` ("legacy": `[Replaceable] readonly attribute
/// (Event or undefined) event`, which the generator cannot make for its
/// union with `undefined`): the event whose listener is running, else
/// `undefined`; assigning replaces it with a data property (WebIDL
/// §3.7.5.2† "[Replaceable]").
fn install_window_event(scope: &mut Scope<'_>, global: Local<'_>) -> Result<()> {
    let get = scope.function(
        "get event",
        0,
        Callable::Function,
        |scope, _args| match page::page(scope)?.ui.current_event {
            Some(k) => clazel_webidl::platform::wrap::<page::Page>(scope, k),
            None => Ok(scope.undefined()),
        },
    )?;
    let set = scope.function("set event", 1, Callable::Function, |scope, args| {
        let realm = scope.current_realm()?;
        let global = scope.global(&realm)?;
        scope.define_property(
            global,
            Key::from("event"),
            PropertyDescriptor {
                value: Some(args.get(0)),
                writable: Some(true),
                enumerable: Some(true),
                configurable: Some(true),
                ..PropertyDescriptor::default()
            },
        )?;
        Ok(scope.undefined())
    })?;
    scope.define_property(
        global,
        Key::from("event"),
        PropertyDescriptor {
            get: Some(get),
            set: Some(set),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )
}

fn install_local_storage(scope: &mut Scope<'_>, global: Local<'_>) -> Result<()> {
    fn text(scope: &mut Scope<'_>, v: Local<'_>) -> Result<String> {
        let s = scope.to_string(v)?;
        scope.string_to_string_lossy(s)
    }
    let storage = scope.new_object()?;
    scope.define_method(storage, "getItem", 1, |scope, args| {
        let key = text(scope, args.get(0))?;
        match page::page(scope)?.hooks.storage_get(&key) {
            Some(v) => Ok(scope.string(&v)),
            None => Ok(scope.null()),
        }
    })?;
    scope.define_method(storage, "setItem", 2, |scope, args| {
        let key = text(scope, args.get(0))?;
        let value = text(scope, args.get(1))?;
        if page::page(scope)?.hooks.storage_set(&key, &value) {
            Ok(scope.undefined())
        } else {
            Err(scope.throw_error(ErrorKind::Error, "QuotaExceededError: the storage is full"))
        }
    })?;
    scope.define_method(storage, "removeItem", 1, |scope, args| {
        let key = text(scope, args.get(0))?;
        page::page(scope)?.hooks.storage_remove(&key);
        Ok(scope.undefined())
    })?;
    scope.define_method(storage, "clear", 0, |scope, _args| {
        page::page(scope)?.hooks.storage_clear();
        Ok(scope.undefined())
    })?;
    scope.define_method(storage, "key", 1, |scope, args| {
        let n = scope.to_number(args.get(0))?;
        let index = if n.is_finite() && n >= 0.0 {
            n as u64
        } else {
            u64::MAX
        };
        match page::page(scope)?.hooks.storage_key(index) {
            Some(v) => Ok(scope.string(&v)),
            None => Ok(scope.null()),
        }
    })?;
    let length = scope.function("get length", 0, Callable::Function, |scope, _args| {
        let n = page::page(scope)?.hooks.storage_length();
        Ok(scope.number(n as f64))
    })?;
    scope.define_property(
        storage,
        Key::from("length"),
        PropertyDescriptor {
            get: Some(length),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;
    scope.define_property(
        global,
        Key::from("localStorage"),
        PropertyDescriptor {
            value: Some(storage),
            writable: Some(false),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )
}

/// The members HTML adds to `Document`, on its prototype; and the page's
/// `document` object, for `currentScript`.
fn install_document(scope: &mut Scope<'_>) -> Result<()> {
    let proto = clazel_webidl::platform::prototype::<page::Page>(scope, InterfaceId::Document)?;
    scope.define_method(proto, "write", 1, |scope, args| {
        super::write::document_write(scope, args, false)?;
        Ok(scope.undefined())
    })?;
    scope.define_method(proto, "writeln", 1, |scope, args| {
        super::write::document_write(scope, args, true)?;
        Ok(scope.undefined())
    })?;
    scope.define_method(proto, "open", 0, |scope, _args| {
        super::write::document_open(scope)?;
        super::globals::document_object(scope)
    })?;
    scope.define_method(proto, "close", 0, |scope, _args| {
        super::write::document_close(scope)?;
        Ok(scope.undefined())
    })?;
    let get_cookie = scope.function("get cookie", 0, Callable::Function, |scope, _args| {
        let s = page::page(scope)?.hooks.cookie_get();
        Ok(scope.string(&s))
    })?;
    let set_cookie = scope.function("set cookie", 1, Callable::Function, |scope, args| {
        let v = scope.to_string(args.get(0))?;
        let v = scope.string_to_string_lossy(v)?;
        page::page(scope)?.hooks.cookie_set(&v);
        Ok(scope.undefined())
    })?;
    scope.define_property(
        proto,
        Key::from("cookie"),
        PropertyDescriptor {
            get: Some(get_cookie),
            set: Some(set_cookie),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;
    let ready_state = scope.function("get readyState", 0, Callable::Function, |scope, _args| {
        let name = match state(scope)?.readiness {
            Readiness::Loading => "loading",
            Readiness::Interactive => "interactive",
            Readiness::Complete => "complete",
        };
        Ok(scope.string(name))
    })?;
    scope.define_property(
        proto,
        Key::from("readyState"),
        PropertyDescriptor {
            get: Some(ready_state),
            enumerable: Some(true),
            configurable: Some(true),
            ..PropertyDescriptor::default()
        },
    )?;

    // The `document` object: node 0's wrapper, which `currentScript` is set
    // on as an own property (the generated interface leaves it out: its type,
    // `HTMLScriptElement`, is not exposed yet).
    let document = clazel_webidl::platform::wrap::<page::Page>(scope, page::Page::node_key(0))?;
    let null = scope.null();
    scope.set(document, Key::from("currentScript"), null)?;
    let handle = scope.persist(document);
    state(scope)?.document_object = Some(handle);
    Ok(())
}
