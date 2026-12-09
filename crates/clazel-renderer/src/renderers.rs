//! The renderers the host shell (`clazel::Host`, phase-2.md item 2.15) runs,
//! named by the kernel's ids: their channels ([`Link`]), the log line of every
//! frame that crosses one, and (phase-7.md 7.0(g)) which of them have left
//! what the host wrote unanswered, and which tabs show the kernel's "this page
//! stopped responding" notice. The host decides nothing here about pages: it
//! tells the kernel what [`Renderers::due`] says, and the kernel decides.
//!
//! **What "not responding" is here.** A renderer whose event loop turns reads
//! its channel, but the host cannot see a read: no safe call tells it how much
//! of what it wrote is still unread (`UnixStream::peek` is unstable, and a
//! `FIONREAD` or CPU-time call would need `clazel-sys`). So the host observes
//! the nearest thing it can: the first frame it wrote to the renderer since its
//! last answer, followed for [`Renderers::after`] by no frame from the renderer
//! and no `FrameReady` from its GPU process (drawn only from a list the renderer
//! sends; a `GpuViewport` alone draws nothing). Frames written later do not
//! restart the clock, so a user clicking on a stuck page does not put the
//! notice off.
//!
//! A page may read and have nothing to say (a click on still text), so at half
//! the time the host gives the kernel the tab's size again (the `probe` of
//! [`Renderers::due`]: a `Resize` with the kernel's own viewport for the tab),
//! which a renderer that reads answers with a paint. A tab with no viewport is
//! not probed, and the kernel shows it no notice anyway. At the full time the
//! host reports the renderer once (`report`: `RendererUnresponsive`); the
//! kernel decides whether its tab shows the notice, at once, in its answer to
//! that event ([`Renderers::notice`]). Any later answer, or the renderer's end,
//! takes the notice down; the user's "wait" ([`Renderers::wait`]) takes it down
//! and starts the clock again; "end" is the host's `end_renderer`.
//!
//! **Where this is wrong.** A renderer that reads but cannot paint yet (a
//! document whose body stalls on the network for longer than the time, after
//! the host has sent some of it) answers no probe, and is reported though it is
//! not stuck; its notice goes when it paints. A host that could see unread
//! bytes would need no probe.

use std::collections::HashMap;
use std::time::{Duration, Instant};

use clazel_ipc::message::codec::{Msg, decode_framed};

use crate::launch::{Link, describe, note};

/// A renderer with a frame from the host unanswered since `since`.
struct Quiet {
    since: Instant,
    probed: bool,
    reported: bool,
}

impl Quiet {
    fn new() -> Quiet {
        let since = Instant::now();
        Quiet {
            since,
            probed: false,
            reported: false,
        }
    }
}

/// The host's renderers, and the notices about them.
pub struct Renderers {
    /// How long a frame may go unanswered before the renderer is reported (10
    /// seconds; tests shorten it).
    pub after: Duration,
    links: HashMap<u64, Link>,
    quiet: HashMap<u64, Quiet>,
    /// The tabs showing the notice, with the renderer each is about, oldest first.
    notices: Vec<(u64, u64)>,
    /// The renderer [`Renderers::due`] reported last, which the kernel's notice is about.
    reporting: Option<u64>,
}

impl Default for Renderers {
    fn default() -> Renderers {
        Renderers {
            after: Duration::from_secs(10),
            links: HashMap::new(),
            quiet: HashMap::new(),
            notices: Vec::new(),
            reporting: None,
        }
    }
}

/// Write `line` to standard error and to the host's `log`, as the host writes its own.
fn say(log: &mut Vec<String>, line: String) {
    eprintln!("{line}");
    log.push(line);
}

impl Renderers {
    /// Renderer `id` runs behind `link`.
    pub fn add(&mut self, id: u64, link: Link) {
        self.links.insert(id, link);
    }

    /// Whether the host runs renderer `id`.
    pub fn has(&self, id: u64) -> bool {
        self.links.contains_key(&id)
    }

    /// The renderers the host runs.
    pub fn ids(&self) -> Vec<u64> {
        self.links.keys().copied().collect()
    }

    /// Write a frame to renderer `id` and log it; false if its channel failed
    /// (true for a renderer the host does not run: there is nothing to write to).
    /// Its clock (see the module) starts, unless it runs.
    pub fn send(&mut self, id: u64, frame: &[u8], log: &mut Vec<String>) -> bool {
        let Some(link) = self.links.get_mut(&id) else {
            return true;
        };
        let ok = link.send(frame);
        self.quiet.entry(id).or_insert_with(Quiet::new);
        say(log, format!("renderer {id} <- {}", describe(frame)));
        ok
    }

    /// Renderer `id` sent `frame`: log it, stop its clock and take its notice
    /// down. False, and nothing done, for a renderer the host does not run.
    pub fn read(&mut self, id: u64, frame: &[u8], log: &mut Vec<String>) -> bool {
        if !self.has(id) {
            return false;
        }
        say(log, format!("renderer {id} -> {}", describe(frame)));
        self.answered(id, log);
        true
    }

    fn answered(&mut self, id: u64, log: &mut Vec<String>) {
        self.quiet.remove(&id);
        let before = self.notices.len();
        self.notices.retain(|&(_, r)| r != id);
        if self.notices.len() != before {
            say(
                log,
                format!("renderer {id} responds again; notice taken down"),
            );
        }
    }

    /// Renderer `id`'s GPU process sent `frame`: an answer only if it is a
    /// `FrameReady`, which only the renderer's list makes.
    pub fn gpu_sent(&mut self, id: u64, frame: &[u8], log: &mut Vec<String>) {
        if let Some(Msg::FrameReady { .. }) = decode_framed(frame) {
            self.answered(id, log);
        }
    }

    /// End renderer `id` as [`Link::finish`] does and log how it ended; nothing
    /// more to wait for or show. Nothing for a renderer the host does not run.
    pub fn finish(&mut self, id: u64, why: &str, grace: Duration, log: &mut Vec<String>) {
        self.quiet.remove(&id);
        self.notices.retain(|&(_, r)| r != id);
        if let Some(link) = self.links.remove(&id) {
            let (status, stderr) = link.finish(grace);
            say(
                log,
                format!("renderer {id} exited: {why}; {status}{}", note(&stderr)),
            );
        }
    }

    /// The renderers whose clock has run to half the time, not yet probed, as
    /// `probe(id)` (none if it gives none), and to the whole time, not yet
    /// reported, as `report(id)`; each is marked done and logged.
    pub fn due<E>(
        &mut self,
        log: &mut Vec<String>,
        report: impl Fn(u64) -> E,
        probe: impl Fn(u64) -> Option<E>,
    ) -> Vec<E> {
        let (after, half) = (self.after, self.after.checked_div(2).unwrap_or(self.after));
        let mut ids: Vec<(u64, bool)> = Vec::new();
        for (&id, q) in self.quiet.iter_mut().filter(|(_, q)| !q.reported) {
            let waited = q.since.elapsed();
            if waited >= after {
                (q.probed, q.reported) = (true, true);
                ids.push((id, true));
            } else if waited >= half && !q.probed {
                q.probed = true;
                ids.push((id, false));
            }
        }
        ids.sort_unstable();
        let mut due = Vec::new();
        for (id, whole) in ids {
            let line = match whole {
                true => format!("renderer {id}: no answer for {after:?}; reported to the kernel"),
                false => {
                    format!("renderer {id}: quiet for {half:?}; the kernel gives its tab's size")
                }
            };
            say(log, line);
            if whole {
                self.reporting = Some(id);
                due.push(report(id));
            } else {
                due.extend(probe(id));
            }
        }
        due
    }

    /// The kernel's notice for `tab`, in its answer to the report of the
    /// renderer [`Renderers::due`] reported last. Logged if it is new.
    pub fn notice(&mut self, tab: u64, log: &mut Vec<String>) {
        let Some(id) = self.reporting.filter(|id| self.has(*id)) else {
            return;
        };
        if !self.notices.iter().any(|&(t, _)| t == tab) {
            self.notices.push((tab, id));
            say(
                log,
                format!("tab {tab}: this page stopped responding (renderer {id})"),
            );
        }
    }

    /// The tabs showing the notice, oldest first. The user answers each with
    /// "end" (the host's `end_renderer` for [`Renderers::renderer_of`]) or
    /// [`Renderers::wait`].
    pub fn notices(&self) -> Vec<u64> {
        self.notices.iter().map(|&(tab, _)| tab).collect()
    }

    /// The renderer the notice of `tab` is about.
    pub fn renderer_of(&self, tab: u64) -> Option<u64> {
        self.notices
            .iter()
            .find(|&&(t, _)| t == tab)
            .map(|&(_, id)| id)
    }

    /// The user's "wait" on the notice of `tab`: the notice goes and the
    /// renderer's clock starts again, so a page still stuck is reported again
    /// after the whole time.
    pub fn wait(&mut self, tab: u64) {
        if let Some(id) = self.renderer_of(tab) {
            self.notices.retain(|&(t, _)| t != tab);
            self.quiet.insert(id, Quiet::new());
        }
    }
}

impl Drop for Renderers {
    fn drop(&mut self) {
        let mut log = Vec::new();
        for id in self.ids() {
            self.finish(id, "host shutting down", Duration::ZERO, &mut log);
        }
    }
}
