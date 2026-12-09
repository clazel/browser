//! The kernel host shell (phase-2.md item 2.15): the I/O around the proven kernel `step`. Each
//! renderer gets a channel (a socket pair on Unix, pipes on Windows; `clazel_renderer::launch`)
//! and a thread that reads whole frames; the id of an event is the id its channel was made for,
//! never anything in a frame. A frame over `MAX_FRAME` (refused from its first 4 bytes) or a
//! closed channel becomes `RendererExited`. Outputs are carried out in order, and every frame,
//! exit and stderr (which names a failed sandbox layer) goes to stderr. The network (item 3.7) is
//! `clazel-net`'s Driver. A `Show` (item 4.12) or `Paint` (5.18) waits in `shown` for the loop.
//! Item 5.23: GPU processes are `launch::Gpus`, which `with_gpu` turns on; the shell routes.
//! Item 5.19: sub-fetch connections run on the same Driver, numbered by `clazel_net::SubConns`.
//! Phase-7.md 7.0(g): a renderer that leaves the host's frames unanswered for
//! `unresponsive_after` is reported to the kernel ([`Host::notices`] has the rule).

use std::collections::HashMap;
use std::process::Command;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::{Duration, Instant};

use clazel_ipc::frame::codec::payload_length;
use clazel_ipc::message::codec::{Msg, decode_framed};
use clazel_kernel::exec::real_urls::{RealFetch, step_real};
use clazel_kernel::exec::records::{
    EventRecord, OutputRecord, StateRecord, TabViewportRecord, init_record,
};
use clazel_net::{ChainVerifier, Driver, Op, Report, SubConns, read_frames};
use clazel_renderer::launch::{self, GpuReport, Gpus, Link, describe};

/// What a socket's reader thread reports; the id is the socket's (a GPU process's, its renderer's).
enum Ev {
    Frame(u64, Vec<u8>),
    Gone(u64, String),
    Net(u64, Report),
    Gpu(u64, GpuReport),
}

/// The host: the kernel state and the renderers (socket and process) it runs.
pub struct Host {
    /// The kernel's state; nothing but `step_real` writes it (tests preload the jar).
    pub state: StateRecord,
    /// Test hook: every connection goes here.
    pub route: Option<std::net::SocketAddr>,
    /// The kernel's connections, on sockets (`clazel-net`).
    net: Driver<Ev>,
    sub: SubConns,
    /// A fixed kernel clock (seconds since 1601) for tests; `None`: wall clock.
    pub clock: Option<u64>,
    table: HashMap<u64, Link>,
    tx: Sender<Ev>,
    rx: Receiver<Ev>,
    command: Box<dyn FnMut(u64) -> Command>,
    gpus: Gpus<Ev>,
    /// Every line the host has printed.
    pub log: Vec<String>,
    /// The kernel's `Show` and `Paint` outputs not yet taken, oldest first.
    pub shown: Vec<OutputRecord>,
    /// Phase-7.md 7.0(g): how long a frame the host wrote to a renderer may go unanswered
    /// before the host reports the renderer to the kernel (10 seconds; tests shorten it).
    pub unresponsive_after: Duration,
    /// The renderers with a frame from the host unanswered, by id.
    quiet: HashMap<u64, Quiet>,
    /// The tabs showing the kernel's "this page stopped responding" notice, with the
    /// renderer it is about, oldest first.
    notices: Vec<(u64, u64)>,
}

/// Phase-7.md 7.0(g): a renderer with a frame from the host unanswered since `since`.
struct Quiet {
    since: Instant,
    /// The host has given the kernel the tab's size again, which a renderer that reads
    /// answers with a paint.
    probed: bool,
    /// The host has told the kernel the renderer is not responding.
    reported: bool,
}

impl Quiet {
    fn new() -> Quiet {
        Quiet {
            since: Instant::now(),
            probed: false,
            reported: false,
        }
    }
}

fn code_points(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

impl Host {
    /// A host whose renderers are started with `command(id)` (the host sets their stdio).
    pub fn new(command: impl FnMut(u64) -> Command + 'static) -> Host {
        let (tx, rx) = channel();
        Host {
            state: init_record::<RealFetch>(),
            route: None,
            net: Driver::new(tx.clone(), Ev::Net),
            sub: SubConns::default(),
            gpus: Gpus::new(tx.clone(), Ev::Gpu),
            clock: None,
            table: HashMap::new(),
            tx,
            rx,
            command: Box::new(command),
            log: Vec::new(),
            shown: Vec::new(),
            unresponsive_after: Duration::from_secs(10),
            quiet: HashMap::new(),
            notices: Vec::new(),
        }
    }

    /// Start GPU processes with `gpu(id)` (item 5.23); without, the host is in text mode.
    pub fn with_gpu(mut self, gpu: impl FnMut(u64) -> Command + 'static) -> Host {
        self.gpus.start_with(gpu);
        self
    }

    /// Test hook, like `route`: validate TLS certificates against the anchors of `verifier()`
    /// instead of Mozilla's. Call it before any connection is opened: it replaces the driver.
    pub fn trust(&mut self, verifier: fn() -> ChainVerifier<'static>) {
        self.net = Driver::with_verifier(self.tx.clone(), Ev::Net, verifier);
    }

    /// Live renderers.
    pub fn live(&self) -> usize {
        self.table.len()
    }

    fn say(&mut self, line: String) {
        eprintln!("{line}");
        self.log.push(line);
    }

    /// The kernel's step, unless its ids are used up (`step_requires`).
    fn step(&mut self, e: EventRecord) -> Vec<OutputRecord> {
        let s = &self.state;
        if s.next_id.checked_add(2).is_none() || s.next_conn.checked_add(21).is_none() {
            self.say("kernel ids exhausted; event dropped".to_owned());
            return Vec::new();
        }
        let old = std::mem::replace(&mut self.state, init_record::<RealFetch>());
        let (s, outputs) = step_real(old, &e);
        self.state = s;
        outputs
    }

    /// Give the kernel an event, after a `Tick`, and carry out its outputs.
    pub fn event(&mut self, e: EventRecord) {
        let time = self.clock.unwrap_or_else(clazel_net::now_1601);
        // The `Tick`'s own outputs too: its sweep fails timed-out sub-fetches (item 5.19).
        let mut outputs = self.step(EventRecord::Tick { time });
        outputs.extend(self.step(e));
        let (mut dead, mut failed) = (Vec::new(), Vec::new());
        for output in outputs {
            if let Some((conn, op)) = self.sub.op(&output) {
                self.net_op(conn, op, &mut failed);
                continue;
            }
            match output {
                OutputRecord::Spawn { id } => {
                    if let Err(e) = self.spawn(id) {
                        self.say(format!("renderer {id}: cannot start: {e}"));
                        dead.push((id, "cannot start"));
                    }
                }
                OutputRecord::ToRenderer { id, bytes } => {
                    if !self.send(id, &bytes) {
                        dead.push((id, "cannot write"));
                    }
                }
                OutputRecord::Kill { id } => self.reap(id, "killed by the kernel", Duration::ZERO),
                OutputRecord::SpawnGpu { id } => {
                    self.gpus.spawn(id).unwrap_or_else(|e| self.say(e))
                }
                OutputRecord::ToGpu { id, bytes } => self.gpus.send(id, &bytes),
                OutputRecord::Connect {
                    conn,
                    host,
                    port,
                    tls,
                } => self.net_op(conn, Op::Connect { host, port, tls }, &mut failed),
                OutputRecord::Send { conn, bytes } => {
                    self.net_op(conn, Op::Send(bytes), &mut failed);
                }
                OutputRecord::Close { conn } => self.net_op(conn, Op::Close, &mut failed),
                show @ OutputRecord::Show { .. } => self.shown.push(show),
                OutputRecord::NotResponding { tab } => self.notice(tab),
                // The Sub* outputs are carried out above. Item 5.17c: the kernel answers only
                // `GpuExited`, `GpuSoftware` and `GpuSiteExit` with the others; this host sends
                // none yet (no software mode; a GPU process's end is only logged, `Gpus::gone`).
                OutputRecord::SubConnect { .. }
                | OutputRecord::SubSend { .. }
                | OutputRecord::SubClose { .. }
                | OutputRecord::SpawnGpuSoftware { .. }
                | OutputRecord::GpuStopped { .. }
                | OutputRecord::GpuAllSoftware => {}
                paint @ OutputRecord::Paint { .. } => self.shown.push(paint),
            }
        }
        dead.into_iter().for_each(|(id, why)| self.exit(id, why));
        for conn in failed {
            self.net_report(conn, Report::Failed("write failed".to_owned()));
        }
    }

    /// Give the driver an operation of the kernel; a failure is reported to
    /// the kernel after its outputs are carried out.
    fn net_op(&mut self, conn: u64, op: Op, failed: &mut Vec<u64>) {
        let (ok, line) = self.net.apply(conn, op, self.route);
        line.into_iter().for_each(|l| self.say(l));
        failed.extend((!ok).then_some(conn));
    }

    /// A connection reported: hand the kernel what it means, if it still wants the connection.
    fn net_report(&mut self, conn: u64, report: Report) {
        let (input, note) = self.net.accept(conn, report);
        note.into_iter().for_each(|l| self.say(l));
        if let Some(input) = input {
            self.event(self.sub.event(conn, input));
        }
    }

    /// The user opens a tab at `url` with a script (`clazel-renderer`'s
    /// format), committed at once as a user script.
    pub fn open_tab(&mut self, url: &str, script: &str) {
        let (url, script) = (code_points(url), Some(script.as_bytes().to_vec()));
        self.event(EventRecord::OpenTab { url, script });
    }

    /// The user opens a tab at `url`, which the kernel fetches; its tab id.
    pub fn open(&mut self, url: &str) -> u64 {
        let (tab, url) = (self.state.next_id, code_points(url));
        self.event(EventRecord::OpenTab { url, script: None });
        tab
    }

    /// The pixels slot `slot` of renderer `id`'s GPU process holds, taken out (item 5.23).
    pub fn take_frame(&mut self, id: u64, slot: u32) -> Option<clazel_gpu::channel::SurfaceFrame> {
        self.gpus.take_frame(id, slot)
    }

    /// The user navigates tab `tab` to `url`: the kernel asks for the page,
    /// and the document is what the network serves.
    pub fn navigate_tab(&mut self, tab: u64, url: &str) {
        let url = code_points(url);
        self.event(EventRecord::NavigateTab { tab, url });
    }

    fn spawn(&mut self, id: u64) -> std::io::Result<()> {
        let (link, reader) = launch::spawn_paired((self.command)(id), self.gpus.take_list(id))?;
        let tx = self.tx.clone();
        std::thread::spawn(move || {
            let on = |frame| tx.send(Ev::Frame(id, frame)).is_ok();
            if let Some(why) = read_frames(reader, payload_length, on) {
                let _ = tx.send(Ev::Gone(id, why));
            }
        });
        self.table.insert(id, link);
        Ok(())
    }

    /// Write a frame to a renderer; false if its socket failed. The renderer's wait for an
    /// answer (7.0(g)) runs from the first frame written since its last answer, so frames
    /// the host keeps writing (a user clicking on a stuck page) do not put it off.
    fn send(&mut self, id: u64, frame: &[u8]) -> bool {
        let Some(link) = self.table.get_mut(&id) else {
            return true;
        };
        let ok = link.send(frame);
        self.quiet.entry(id).or_insert_with(Quiet::new);
        self.say(format!("renderer {id} <- {}", describe(frame)));
        ok
    }

    /// Close the socket, wait up to `grace` for the process to exit on its
    /// own, then kill it; report how it ended and what it wrote to stderr. Its GPU process too.
    fn reap(&mut self, id: u64, why: &str, grace: Duration) {
        let gpu = self.gpus.finish(id, why, grace);
        gpu.into_iter().for_each(|l| self.say(l));
        self.quiet.remove(&id);
        self.notices.retain(|&(_, r)| r != id);
        let Some(link) = self.table.remove(&id) else {
            return;
        };
        let (status, stderr) = link.finish(grace);
        let note = launch::note(&stderr);
        self.say(format!("renderer {id} exited: {why}; {status}{note}"));
    }

    /// A renderer is gone (or never started): tell the kernel.
    fn exit(&mut self, id: u64, why: &str) {
        self.reap(id, why, Duration::from_secs(1));
        self.event(EventRecord::RendererExited { id });
    }

    /// Phase-7.md 7.0(g): the user's word to end renderer `id`, whose page
    /// stopped responding. The process is killed at once (a page stuck in a
    /// loop never reads the closed socket), and the kernel is told it exited,
    /// as for any other exit; other renderers are not touched. Does nothing
    /// for a renderer the host no longer has.
    pub fn end_renderer(&mut self, id: u64) {
        if self.table.contains_key(&id) {
            self.reap(id, "ended on the user's word", Duration::ZERO);
            self.event(EventRecord::RendererExited { id });
        }
    }

    /// Phase-7.md 7.0(g): the tabs showing the kernel's "this page stopped responding"
    /// notice, oldest first. The user answers each with [`Host::end_unresponsive`] or
    /// [`Host::wait_unresponsive`].
    ///
    /// **What "not responding" is here.** A renderer whose event loop turns reads its
    /// channel, but the host cannot see a read: no safe call tells it how much of what it
    /// wrote is still unread (`UnixStream::peek` is unstable, and a CPU-time call would
    /// need `clazel-sys`). So the host observes the nearest thing it can: the first frame it
    /// wrote to the renderer since its last answer, followed for [`Host::unresponsive_after`]
    /// by no frame from the renderer and no `FrameReady` from its GPU process (drawn from a
    /// list only the renderer sends). A page may read and have nothing to say (a click on
    /// still text),
    /// so at half the time the host first gives the kernel the tab's size again (a
    /// `Resize` with the kernel's own viewport for it): a renderer that reads answers that
    /// with a paint, which its GPU process answers with `FrameReady`. A tab with no
    /// viewport is not probed, and the kernel shows it no notice anyway. Only then is the
    /// renderer reported (`RendererUnresponsive`), once; the kernel decides whether a tab
    /// shows the notice. Any later frame from it, or its end, takes the notice down.
    ///
    /// **Where this is wrong.** A renderer that reads but cannot paint yet (a document
    /// whose body stalls on the network for longer than the time, after the host has sent
    /// some of it) answers no probe, and is reported though it is not stuck; its notice
    /// goes when it paints. A host that could see unread bytes would not need the probe.
    pub fn notices(&self) -> Vec<u64> {
        self.notices.iter().map(|&(tab, _)| tab).collect()
    }

    /// The user's "end" on the notice of `tab`: [`Host::end_renderer`] for its renderer.
    pub fn end_unresponsive(&mut self, tab: u64) {
        if let Some(&(_, id)) = self.notices.iter().find(|&&(t, _)| t == tab) {
            self.end_renderer(id);
        }
    }

    /// The user's "wait" on the notice of `tab`: the notice goes and the renderer's wait
    /// starts again, so a page still stuck is reported again after the whole time.
    pub fn wait_unresponsive(&mut self, tab: u64) {
        let Some(&(_, id)) = self.notices.iter().find(|&&(t, _)| t == tab) else {
            return;
        };
        self.notices.retain(|&(t, _)| t != tab);
        self.quiet.insert(id, Quiet::new());
        self.say(format!("renderer {id}: the user waits"));
    }

    /// The kernel's notice for `tab`, about the renderer of the tab.
    fn notice(&mut self, tab: u64) {
        let renderer = self
            .state
            .renderers
            .iter()
            .find(|r| r.tab == tab)
            .map(|r| r.id);
        if let Some(id) = renderer
            && !self.notices.iter().any(|&(t, _)| t == tab)
        {
            self.say(format!(
                "tab {tab}: this page stopped responding (renderer {id})"
            ));
            self.notices.push((tab, id));
        }
    }

    /// Renderer `id` answered (7.0(g)): its wait ends, and its notice goes.
    fn answered(&mut self, id: u64) {
        self.quiet.remove(&id);
        let before = self.notices.len();
        self.notices.retain(|&(_, r)| r != id);
        if self.notices.len() != before {
            self.say(format!("renderer {id} responds again; notice taken down"));
        }
    }

    /// 7.0(g): probe or report every renderer whose wait has run long enough.
    fn check_quiet(&mut self) {
        let after = self.unresponsive_after;
        let half = after.checked_div(2).unwrap_or(after);
        let mut due: Vec<(u64, bool)> = self
            .quiet
            .iter()
            .filter(|(_, q)| !q.reported)
            .filter_map(|(&id, q)| {
                let waited = q.since.elapsed();
                if waited >= after {
                    Some((id, true))
                } else if waited >= half && !q.probed {
                    Some((id, false))
                } else {
                    None
                }
            })
            .collect();
        due.sort_unstable();
        for (id, report) in due {
            if let Some(q) = self.quiet.get_mut(&id) {
                q.probed = true;
                q.reported = report;
            }
            if report {
                self.say(format!("renderer {id}: no answer for {after:?}"));
                self.event(EventRecord::RendererUnresponsive { id });
            } else {
                self.probe(id);
            }
        }
    }

    /// Give the kernel the size of renderer `id`'s tab again, if it has one.
    fn probe(&mut self, id: u64) {
        let Some(tab) = self
            .state
            .renderers
            .iter()
            .find(|r| r.id == id)
            .map(|r| r.tab)
        else {
            return;
        };
        let size = self.state.viewports.iter().find(|v| v.tab == tab);
        if let Some(&TabViewportRecord {
            width,
            height,
            scale,
            ..
        }) = size
        {
            self.say(format!(
                "renderer {id}: no answer yet; the tab's size again"
            ));
            self.event(EventRecord::Resize {
                tab,
                width,
                height,
                scale,
            });
        }
    }

    /// Handle one thing a renderer's socket reported, waiting up to `wait`.
    /// What a renderer the host no longer has sends is dropped.
    pub fn pump(&mut self, wait: Duration) -> bool {
        self.check_quiet();
        match self.rx.recv_timeout(wait) {
            Ok(Ev::Frame(id, bytes)) if self.table.contains_key(&id) => {
                self.say(format!("renderer {id} -> {}", describe(&bytes)));
                self.answered(id);
                self.event(EventRecord::FromRenderer { id, bytes });
            }
            Ok(Ev::Gone(id, why)) if self.table.contains_key(&id) => self.exit(id, &why),
            Ok(Ev::Net(conn, report)) => self.net_report(conn, report),
            Ok(Ev::Gpu(id, GpuReport::Frame(bytes))) if self.gpus.has(id) => {
                // Only a frame drawn from the renderer's list is its answer.
                if matches!(decode_framed(&bytes), Some(Msg::FrameReady { .. })) {
                    self.answered(id);
                }
                self.event(EventRecord::FromGpu { id, bytes });
            }
            Ok(Ev::Gpu(id, GpuReport::Pixels(frame))) => self.gpus.keep(id, frame),
            Ok(Ev::Gpu(id, GpuReport::Gone(why))) => self.gpus.gone(id, &why, &mut self.log),
            Ok(_) => {}
            Err(_) => {
                // Idle, the kernel's clock still moves, so its timeouts fire.
                let time = self.clock.unwrap_or_else(clazel_net::now_1601);
                self.event(EventRecord::Tick { time });
                return false;
            }
        }
        true
    }

    /// Pump until no renderer is left or `limit` passes; whether none is left.
    pub fn run(&mut self, limit: Duration) -> bool {
        let end = Instant::now()
            .checked_add(limit)
            .unwrap_or_else(Instant::now);
        while !self.table.is_empty() && Instant::now() < end {
            self.pump(Duration::from_millis(100));
        }
        self.table.is_empty()
    }
}

impl Drop for Host {
    fn drop(&mut self) {
        for id in self.table.keys().copied().collect::<Vec<_>>() {
            self.reap(id, "host shutting down", Duration::ZERO);
        }
    }
}
