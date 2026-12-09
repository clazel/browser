//! The kernel host shell (phase-2.md item 2.15): the I/O around the proven kernel `step`. Each
//! renderer gets a channel (a socket pair on Unix, pipes on Windows; `clazel_renderer::launch`)
//! and a thread that reads whole frames; the id of an event is the id its channel was made for,
//! never anything in a frame. A frame over `MAX_FRAME` (refused from its first 4 bytes) or a
//! closed channel becomes `RendererExited`. Outputs are carried out in order, and every frame,
//! exit and stderr (which names a failed sandbox layer) goes to stderr. The network (item 3.7) is
//! `clazel-net`'s Driver. A `Show` (item 4.12) or `Paint` (5.18) waits in `shown` for the loop.
//! Item 5.23: GPU processes are `launch::Gpus`, which `with_gpu` turns on; the shell routes.
//! Item 5.19: sub-fetch connections run on the same Driver, numbered by `clazel_net::SubConns`.

use std::process::Command;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::{Duration, Instant};

use clazel_ipc::frame::codec::payload_length;
use clazel_kernel::exec::real_urls::{RealFetch, step_real};
use clazel_kernel::exec::records::{EventRecord, OutputRecord, StateRecord, init_record};
use clazel_net::{ChainVerifier, Driver, Op, Report, SubConns, read_frames};
use clazel_renderer::launch::{self, GpuReport, Gpus};
use clazel_renderer::renderers::Renderers;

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
    /// The renderers (before `gpus`, so dropped first), and phase-7.md 7.0(g)'s notices.
    pub renderers: Renderers,
    tx: Sender<Ev>,
    rx: Receiver<Ev>,
    command: Box<dyn FnMut(u64) -> Command>,
    gpus: Gpus<Ev>,
    /// Every line the host has printed.
    pub log: Vec<String>,
    /// The kernel's `Show` and `Paint` outputs not yet taken, oldest first.
    pub shown: Vec<OutputRecord>,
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
            renderers: Renderers::default(),
            tx,
            rx,
            command: Box::new(command),
            log: Vec::new(),
            shown: Vec::new(),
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
        self.renderers.ids().len()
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
                    if !self.renderers.send(id, &bytes, &mut self.log) {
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
                OutputRecord::NotResponding { tab } => self.renderers.notice(tab, &mut self.log),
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

    /// Give the driver an operation of the kernel; a failure is reported after its outputs.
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

    /// The user opens a tab at `url` with a script (`clazel-renderer`'s), committed at once.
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

    /// The user navigates tab `tab` to `url`: the kernel asks the network for the page.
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
        self.renderers.add(id, link);
        Ok(())
    }

    /// End a renderer and its GPU process, each given `grace` to exit on its own, and log how.
    fn reap(&mut self, id: u64, why: &str, grace: Duration) {
        let gpu = self.gpus.finish(id, why, grace);
        gpu.into_iter().for_each(|l| self.say(l));
        self.renderers.finish(id, why, grace, &mut self.log);
    }

    /// A renderer is gone (or never started): tell the kernel.
    fn exit(&mut self, id: u64, why: &str) {
        self.reap(id, why, Duration::from_secs(1));
        self.event(EventRecord::RendererExited { id });
    }

    /// 7.0(g): the user's word to end renderer `id`, at once; the kernel is told it exited.
    pub fn end_renderer(&mut self, id: u64) {
        if self.renderers.has(id) {
            self.reap(id, "ended on the user's word", Duration::ZERO);
            self.event(EventRecord::RendererExited { id });
        }
    }

    /// 7.0(g): report each renderer `renderers` says is due, or give the kernel its tab's size.
    fn check_due(&mut self) {
        let probe = |id| {
            let r = self.state.renderers.iter().find(|r| r.id == id)?;
            let v = self.state.viewports.iter().find(|v| v.tab == r.tab)?;
            Some(EventRecord::Resize {
                tab: v.tab,
                width: v.width,
                height: v.height,
                scale: v.scale,
            })
        };
        let report = |id| EventRecord::RendererUnresponsive { id };
        for e in self.renderers.due(&mut self.log, report, probe) {
            self.event(e);
        }
    }

    /// Handle one thing a socket reported, waiting up to `wait`; a gone renderer's is dropped.
    pub fn pump(&mut self, wait: Duration) -> bool {
        self.check_due();
        match self.rx.recv_timeout(wait) {
            Ok(Ev::Frame(id, bytes)) if self.renderers.read(id, &bytes, &mut self.log) => {
                self.event(EventRecord::FromRenderer { id, bytes });
            }
            Ok(Ev::Gone(id, why)) if self.renderers.has(id) => self.exit(id, &why),
            Ok(Ev::Net(conn, report)) => self.net_report(conn, report),
            Ok(Ev::Gpu(id, GpuReport::Frame(bytes))) if self.gpus.has(id) => {
                self.renderers.gpu_sent(id, &bytes, &mut self.log);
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
        while self.live() > 0 && Instant::now() < end {
            self.pump(Duration::from_millis(100));
        }
        self.live() == 0
    }
}
