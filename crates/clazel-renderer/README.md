# clazel-renderer

The renderer process. Its first act is to enter the OS sandbox
(`sandbox::enter`, Phase 2), before it reads a byte. Then it takes the
documents the kernel commits to it (`Commit`, `Body` frames, `BodyEnd`;
phase-4.md item 4.12): a user script (kind 1) is JavaScript, run in an empty
document (item 7.17 retired Phase 2's line format), and a document (kind 0)
goes through the document pipeline of phase-4.md item 4.13 and is sent back as
one `Display`.

Tier 0: tests only. The pipeline is glue; every step that reads the page's
bytes is a function of the crate that proves it, at that crate's own tier.

## The page's scripts and event loop (item 7.17)

The graphical renderer (`run_graphics`, `page/`) gives the document's bytes,
as its `Body` frames arrive, to `clazel-web`'s page
(`scripting::Page::for_stream`: the HTML parser over an input stream that
grows, HTML's script processing over the generated WebIDL bindings) and keeps
it running:

- **As the response arrives** (`page/incoming.rs`): the content type and the
  encoding are decided from the first 1445 bytes (MIME Sniffing's resource
  header, which holds the encoding prescan's 1024), or the whole body if it
  is shorter, the same decisions the whole body gives; then each piece is
  decoded up to its last whole character (a CR waits for the next piece, so
  a CR LF split between two is one newline) and parsed, and the document's
  scripts run as the parser reaches them, with the processing model of item
  7.15 (`async`, `defer`, `nomodule`, parser-blocking scripts, modules,
  `document.currentScript`, `document.write` at the insertion point, the
  load events). The parser reads a piece up to 64 characters short of its
  end until `BodyEnd` (`clazel-treebuilder`'s `Incremental::append`). A
  linked sheet is fetched once the parser has reached its `link`. Nothing
  is painted before `BodyEnd` and the sheets linked by then.
  An external script is a `FetchScript { request, url }` (the page's own ids
  from 1, the absolute URL); the kernel's `ScriptResponse`, `ScriptBody`,
  `ScriptEnd` or `ScriptFailed` give it back. Once the response has ended, a
  page waits for no script to be painted: a script that arrives later (or the
  rest of a document whose parser it blocked) changes the page and it is
  painted again.
- **The event loop** (`Scripts::tick`, run by the renderer's loop between the
  kernel's messages): timers (`setTimeout`, `setInterval`), tasks, microtasks
  (`queueMicrotask`, promise jobs) and `requestAnimationFrame` callbacks (run
  when the page is about to be painted). The clock is the page's
  (`clazel_web::scripting::time::Clock`; a test moves its own).
- **After a script changed the document** the style sources and the title are
  collected again (`Page::settle`), the page is laid out and painted again, and
  `Title` is sent if it changed. A linked sheet answered earlier is read again
  from what it answered; a `link` that a script adds is fetched, once per
  `href`.
- **The kernel's messages from script**: `location.href = …` is `Navigate`;
  `history.pushState` and `replaceState` are `UpdateUrl`; `document.cookie` and
  `localStorage` are Phase 2's messages, each read waiting for its answer in the
  middle of the script; `console` goes to standard error. A `javascript:` URL
  (a link that was clicked, or `location` set to one) is run by the page and is
  never a `Navigate`.
- **The socket is shared** by the loop and the natives (`page/link.rs`): a
  message that arrives while a native waits for its answer is kept and read
  next. The binary sets a 20 ms read timeout on its end of the socket before it
  enters the sandbox (the renderer can make no thread and no `poll` call after
  it), so the loop gets a turn between the kernel's messages; where the
  descriptor is not a socket (Windows), timers run when a message arrives.

- **`fetch()` and `XMLHttpRequest`** (item 7.16, `clazel-web`'s
  `scripting::fetch`) are the kernel's `Fetch`: the kernel does the CORS
  check, ORB and the credentials, and answers with `FetchResponse`,
  `FetchBody` chunks and `FetchEnd`, or `FetchFailed`, each given to the page
  as it arrives and run as a task. A response has only a status, its
  `Content-Type` and its body (the kernel sends no other header); a body over
  `MAX_BODY` is a network error.

What is not done: a pending `requestAnimationFrame` animation is not kept
going without another event.

### Limits (item 7.19)

A page's scripts run within these limits, each with its error. They are the
renderer's choice (`page::scripts::limits` and `loop_limits`; the engine
fixes none), and every field is named, so a limit the engine adds must be
chosen there.

| Limit | Value | Past it |
|---|---|---|
| Heap (`heap_bytes`) | 512 MiB | `RangeError` ("Out of memory: the heap limit was reached"); the engine's `OutOfMemory` once a page that catches it spends the 64 KiB reserve too, and the page then runs no more script |
| Value stack (`value_stack_bytes`) | 8 MiB (1 Mi slots) | `RangeError` ("Maximum call stack size exceeded") |
| Nested native calls (`native_depth`) | 32 | `RangeError` ("Maximum call stack size exceeded") |
| Source and JSON nesting (`nesting_depth`) | 128 | `SyntaxError` ("script nested too deeply" for a script; `eval`, `Function` and `JSON.parse` give their own message); `RangeError` for `JSON.stringify` |
| RegExp backtrack stack (`regexp_backtrack_entries`) | 1 Mi entries | `RangeError` ("Maximum regular expression backtracking depth exceeded") |
| JIT code (`code_bytes`) | 64 MiB | the JIT stops compiling; not an error |
| Pending timers (`max_timers`) | 65,536 | `RangeError` from `setTimeout` and `setInterval` ("too many active timers") |
| Queued tasks (`max_tasks`) | 65,536 | the task is refused (`TooManyTasks`) and does not run |
| Queued microtasks (`max_microtasks`) | 1,048,576 | `RangeError` from `queueMicrotask` |
| A prototype chain walked (the VM's `MAX_PROTO_DEPTH`, fixed) | 100,000 | `RangeError` ("Maximum prototype chain length exceeded") |
| Fetches in flight (the kernel's `max_subfetches_at_once`, `max_subfetches_per_document`) | 8 at once, 64 a document | `ScriptFailed`, `StyleFailed` or `FetchFailed` at once; the renderer sends what the page asks, and the kernel bounds it |
| `fetch()` and XHR requests a page has in flight (`clazel-web`'s `fetch::MAX_IN_FLIGHT`) | 1,024 | a network error at once: `fetch()` rejects with a `TypeError`, an XHR fires `error` |

**Why the stack limits are these.** The renderer can make no thread once it is
sandboxed (its seccomp list has no `clone`, phase-7.md 7.0(e)), so the engine parses and
compiles on the renderer's main thread (`clazel_js::set_inline_parsing`), with
the platform's stack: 8 MiB on Linux and macOS. In an unoptimised build a
parse takes up to about 32 KiB of it for each level of `nesting_depth`, and a
nested native call about 40 KiB; 128 levels and 32 calls fit together, with a
deep `eval` inside 31 native calls (`crates/clazel/tests/hostile_scripts.rs`
runs that page). The parse stops at the limit (`clazel-js-syntax`'s
`parse_within`), so 10^6 nested brackets take no more stack than the limit does. The
deepest script among the vendored test suites and fixture sites (React's
TodoMVC bundle) is 55 levels high. Windows' main thread has 1 MiB, which these
limits do not fit in an unoptimised build: open (a linker `/STACK` for the binary is the likely fix).

**A page that never yields** (`while (true) {}`, `(a+)+b` on a long input, a
`MutationObserver` that mutates in its callback, a microtask that queues
itself) is stopped by no limit, as in other engines. Phase-7.md 7.0(g)
decides it, with nothing added to the renderer. The host notices a renderer
that leaves what it wrote unanswered for 10 seconds ([`renderers`](src/renderers.rs)
says how, and where that is wrong: the host cannot see a read, so it probes
with the tab's size, which a renderer that reads answers with a paint) and
reports it to the kernel, which shows the "this page stopped responding"
notice only for a visible tab (`theorem_not_responding`). The user ends the
renderer (`Host::end_renderer`; the kernel forgets the tab as for any
exit, and other tabs are not affected) or waits (`Renderers::wait`;
a page still stuck gets the notice again). `crates/clazel/tests/
not_responding.rs` runs this with real renderers and GPU processes.

`crates/clazel/tests/hostile_scripts.rs` runs 7.19's hostile pages in real
sandboxed renderers beside a well-behaved tab, whose log must be the same as
when it runs alone.

**Events and input** (item 7.14, `clazel-web`'s `scripting::input`): in a page
that runs scripts, a click `Input` is hit-tested through layout (`Page::
hit_test`: the deepest element or text node whose client rectangle holds the
point, the later of two equally deep ones, else the document element) and
becomes `mousemove`, `mousedown`, `mouseup` and `click` at it, with the
default actions a click nobody cancels has: a link is `Navigate` (a
`javascript:` URL is run by the page), a submit button submits its form
(`Navigate` for a `GET`, `Submit` for a `POST`), a checkbox toggles, focus
moves. A scroll `Input` is a cancelable `wheel` event first; if it was not
canceled the page scrolls and gets a `scroll` event; the page is painted
again when a listener ran. A key `Input` (`kind` 2; `key` is a Unicode
scalar, 8, 9, 13, 27 and 127 for Backspace, Tab, Enter, Escape and Delete,
0xF700 to 0xF703 for the arrows, as `NSEvent.characters` gives them) goes to
the focused element, or the body, with the default actions of Tab, Enter,
Backspace and text. The host's window sends no key `Input` yet, and its
`Input` has no modifier keys, button or pointer position for moves. A page
without scripts (its engine did not start, or a `text/plain` document) keeps
the old hit-the-link-regions click. Hit testing ignores `z-index`, clipping,
`visibility` and `pointer-events`. User activation (HTML §6.4†) is the
page's (`clazel-web`'s `user_activation`); the kernel's own record for item
7.16's `theorem_popup_needs_input` is the kernel's, from the `Input` it
forwards.

## The GPU process's list socket (item 5.23), for item 5.20

The host starts a renderer paired with a GPU process (`launch::Gpus`,
`launch::spawn_with_list`) with `--list-fd N`: a socket inherited by number
(its close-on-exec flag cleared for that one start, through `clazel-sys`). The
renderer (`main.rs`) opens it again through `/dev/fd/N` **before** entering its
sandbox, reads its `--font PATH` files then too, and runs `run_graphics`, which
writes each display list with `clazel_gpu::channel::write_list` (`frame_bytes`: 4
bytes of length, little-endian, then the list as `clazel_displaylist` encodes it,
at most 256 MiB), the one definition of the framing, which the GPU process reads.
The kernel's `Viewport` gives the size to lay out at; the GPU process draws every
list in order at the size its `GpuViewport` gives. Without `--list-fd` (text mode,
no GPU process) the text path (`Display`) runs, as item 5.18 decided. Only macOS
passes `--list-fd` so far.

`launch` also holds the host's side of the GPU processes (`Gpus`: start, reader
threads, the ring of pixels, ending with the renderer) and the log's rendering of a
frame (`describe`), so that the host shell (`crates/clazel/src`) only routes and
stays under its 300 lines.

## The document pipeline (`src/pipeline.rs`)

| Step | Function | Crate, item |
|------|----------|-------------|
| Content type | parse a MIME type from bytes, then the MIME type sniffing algorithm with it as the supplied type | `clazel-mime`, Phase 1 |
| Encoding | the encoding sniffing algorithm (BOM, transport `charset`, prescan of 1024 bytes, windows-1252) | `clazel-html` `sniff/`, 4.2 |
| Decoding | Encoding §6 "decode" (UTF-8, the single-byte encodings, UTF-16, replacement, x-user-defined) | `clazel-encoding`, 4.3 |
| Parsing | preprocessing, the tokenizer and the tree builder (`exec::driver::parse_real`) | `clazel-html`, `clazel-treebuilder`, 4.7, 4.10 |
| Change the encoding | on the parser's first `ChangeEncoding`: §13.2.3.4, then decode and parse once more, confidence certain | `clazel-html` `sniff/`, 4.2 |
| Links | the document base URL (first `<base href>`), each `<a href>` and `<iframe src>` parsed against it; one that fails is not a link | `clazel-url`, Phase 1 |
| Layout | title, lines of the terminal's width, numbered links | `clazel-text`, 4.14 (tier 0) |

`text/plain` is decoded with the same sniff and shown as one preformatted
block; any other type shows "`<type>` is not shown" with the URL; an encoding
with no decoder here (the multi-byte ones, item 4.4) shows "encoding `<name>`
is not supported" and no links. The modelling choices are listed at the top
of `src/pipeline.rs`.

The host passes the terminal width as `--width N` (default 80).

## What is checked, and how

- `tests/pipeline.rs`: one test per rule (title, text and resolved links;
  `<base href>`; an unparsable `href`; sniffing an absent or unknown type;
  `text/plain`; other types; transport encoding, BOM and prescan; the
  restart; an encoding without a decoder; the `<meta content>` mapping; the
  display limit; hostile bytes never panic).
- `tests/conformance_encoding.rs`: every html5lib-tests `encoding/*.dat`
  case through the pipeline's HTML path, the restart included: the seven
  cases `clazel-html`'s sniffer test lists as needing the parser's restart
  pass here.
- `crates/clazel/tests/browse.rs`: `clazel browse` against an in-process
  server through the real sandboxed renderer, following a link it parsed.

## The display limit

A `Display` must fit one frame (`MAX_FRAME`, 1 MiB). A page whose title,
text and links are larger is cut: the title to 1024 characters, the links to
a quarter of the frame, the text at a line to the rest, and its last line
says how much was kept.

## Memory

The renderer is single-threaded and allocates in proportion to the body.
With `B` the body's bytes (at most 64 MiB, `MAX_BODY`, checked as the
`Body` frames arrive), `N` the nodes of the tree (at most
`clazel_dom::exec::MAX_NODES` = 4,000,000):

| Term | Bound | At the limits |
|------|-------|---------------|
| The body | `B` | 64 MiB |
| Decoded input (every decoder gives at most one code point per byte) | `4·B` | 256 MiB |
| The preprocessed copy the driver tokenizes | `4·B` | 256 MiB |
| Node records (`ExecNode`, 168 bytes, checked by a test) and child lists | `176·N` | 671 MiB |
| Text node data (each input code point is in at most one `Text` node) | `4·B` | 256 MiB |
| Attributes | see below | not bounded by `B` |
| The page (`clazel-text`'s bound: `2·(T + A) + 162·N` characters) | at most 4 bytes each | see below |
| The `Display` frame | 1 MiB | 1 MiB |

The first parse's tree and input are freed before a restart builds the
second, so the parser's terms count once.

What this does not bound, stated plainly: the tree builder copies an
element's attributes each time it reconstructs the active formatting
elements or runs the adoption agency, so attribute storage grows with the
number of copies (at most `N`) times the largest attribute list, not with
`B`; and the page's text is bounded by `T + A + N`, not by `B` alone. Both
are capped by `MAX_NODES` but the cap is large (gigabytes in the worst
case).

Measured (Phase 4 item 4.16, `crates/clazel/tests/hostile_pages.rs`):
each hostile page is loaded into a real sandboxed renderer, and its peak
resident set (`VmHWM` on Linux, sampled with `ps` on macOS) is checked
against these terms for the page's `B`, `N` and attributes, plus 16 MiB for
the process itself. On macOS arm64, debug build: 64 MiB of words, 1,007
MiB of a 1,361 MiB bound; 64 MiB of `&amp;` (an ignored test), 675 MiB;
a page cut at `MAX_NODES`, 1,327 of 3,480 MiB; the active formatting list
reconstructed 2,000 times (604,305 nodes from 18,977 bytes, 57 MiB of
attribute copies), 335 of 571 MiB; every other page under 20 MiB.

## The graphical pipeline (phase-5.md item 5.20)

`src/page/`, beside item 4.13's text path (`pipeline.rs`, `Display`), which
stays as it is until item 5.26 (item 5.18's decision). `run_graphics(r, w,
list, fonts)` reads the kernel's messages from `r`, sends `Title` and
`Navigate` to `w`, and writes display lists to `list`, the GPU process's
socket:

1. to 4. item 4.13's content type, encodings, parse and base URL;
   `text/plain` becomes one `pre` block and any other type a drawn notice;
5. the style sources in tree order (item 5.8): `style` elements, links and
   `style` attributes;
6. the wait for linked sheets (`page/sheets.rs`, item 5.19): a
   `FetchStyle` for each `<link rel=stylesheet>` whose `media` matches the
   viewport (800 by 600 before the first `Viewport`), with its `href` as
   written (the kernel resolves it against the document's URL); nothing is
   painted until every one is answered (`StyleResponse`, `StyleBody`,
   `StyleEnd`, or `StyleFailed`, which the kernel also sends after 60
   seconds without an answer). Each answer is HTML §4.6.8.23's "process this
   type of linked resource" (`Sources::link_loaded`: the content type, the
   quirks-mode same-origin exception, decoding with the response's charset
   or the `link`'s or the document's encoding per CSS Syntax 3 §3.2, and
   parsing); a failed sheet is left out;
7. to 10. the cascade (5.7) for the viewport in CSS pixels, boxes (5.13),
   layout at the viewport's width (5.14, 5.15) in the fonts read before the
   sandbox, paint (5.16) at the viewport's scale;
11. per frame (`page/frame.rs`): the items that meet the viewport at the
    scroll offset, offset by it, the glyph masks (5.17) the GPU process does
    not hold yet, encoded (5.17a) and written as a 4-byte big-endian length
    and the list;
12. `Title` when the title changes.

`Viewport` lays out and paints again; `Input` scrolls (clamped to the page)
and paints again, or (item 7.14) hit-tests a click through the layout and
gives the events to the page (above), or gives a key to the focused element. `src/page/mod.rs` lists every modelling
choice; `src/page/state.rs` states each state and contract.

### Decisions taken for 5.20

- **A sibling module, not `pipeline.rs` itself**: the text path stays whole
  for Phases 2 to 4's tests, and `page/` calls its steps 1 to 4.
- **Fonts**: `--font PATH` arguments, read in `main.rs` before the sandbox
  is entered; the first face of each file; the bytes live for the process.
  With no face, layout uses em boxes and no text is drawn.
- **`text/plain` and notices** are made into HTML documents (`<pre>` and
  `<p>`, escaped) and drawn by the same pipeline with the user agent sheet.
- **The viewport**: at most 8,192 device pixels a side (the GPU process's
  limit); scale 2, or 1 for any other value; the CSS viewport is the device
  one divided by the scale. Nothing is painted before a viewport, or for a 0
  by 0 one.
- **The title** is `document.title` (the first `title`, stripped and
  collapsed), at most 1,024 characters, sent when it differs from the last
  one sent.
- **Scroll** is vertical, clamped to the page's height; a click goes to the
  element under it (item 7.14; in a page without scripts, to the topmost
  link region).
- **Masks** stay live in the GPU process across lists under ids the
  renderer gives, within 5.17a's limits (65,536 masks, 64 MiB): uploaded
  once, freed only when a frame's new masks would pass a limit; a frame's
  fills, clips and glyphs are capped at half of 5.17a's item limit, its
  clip kept balanced.
- **The socket's framing** was first a 4-byte big-endian length of 5.20's
  own; item 5.23 made it `clazel_gpu::channel`'s (little-endian), the GPU
  process's reader, so there is one definition, and
  `the_gpu_process_reads_what_the_renderer_writes` checks the two ends agree.

### What waits

- **The list socket on Linux and Windows**: wired on macOS (item 5.23: the
  host clears close-on-exec with `clazel_sys::macos::clear_close_on_exec` and
  passes `--list-fd`); Linux needs the same `clazel-sys` call, and neither has a
  GPU process yet.
- **A sheet's status**: `StyleResponse` (item 5.19) carries the content
  type but no status, so any final response counts as HTML's "success";
  a 404 page served as `text/css` (or as anything, same-origin, in quirks
  mode) is applied. The kernel would have to send the status, or fail
  non-ok responses, for this to be exact.
- **`<base href>` and sheets**: the kernel resolves a sheet's `href` against
  the document's URL, not its base URL.
- **Keys**: a key `Input` reaches a page that runs scripts (item 7.14); the
  host (5.23) still sends Space, Page Up/Down and Up/Down as scrolls instead,
  and no key `Input`.

### Memory (item 5.20's terms, added to 4.13's above)

Sizes measured on this build (aarch64, `std::mem::size_of`): a computed
style 432 bytes, a box 120, a box fragment 96 (`Option` adds 8), a line box
56, a placed glyph 24, a paint item 56, a 5.17a item 32, a style sheet
source 216. With `N` nodes and `M` boxes (item 5.13 makes at most a
principal box, a marker and wrappers per node; 5.26 measures `M`):

| Term | Bound | At `N` = 4,000,000 |
|------|-------|--------------------|
| Style sheets (`style` element text is in the tree, counted above; parsed rules) | in proportion to their text | not separately bounded |
| Linked sheets (item 5.19): the bodies being received, and each sheet's text while it is parsed | at most `MAX_BODY` (64 MiB) each; at most 8 in flight at once and 64 per document (the kernel's limits); the parsed rules are kept with the sources | 512 MiB of bodies in flight at most |
| The computed table (one record per node) | `432·N` | 1.7 GB |
| Each box's style while laying out and painting (`flow::style::box_styles`, made by each pass) | `432·M` | `M` boxes |
| The box tree, fragments and layout state | about `350·M` | `M` boxes |
| Glyphs (one per character, in shaping, lines and paint) | `24·C` per copy, three copies | `C` characters ≤ the text's |
| The display list | `56` per item, at most one background, four border strips, three decorations and a text item per box or run | in proportion to `M` and runs |
| One frame's 5.17a items | at most 524,288 draws (32 bytes) and the new masks | 16 MiB and at most 64 MiB of coverage |

Only the display list is kept between frames (with the document tree, the
style sources and the mask table); the computed table, boxes and fragments
are dropped once a viewport's list is painted. None of this is measured yet:
item 5.26's hostile pages measure it, as 4.16's did for the text path.
