//! A watchdog: a thread that stops a runtime with its
//! [`Terminator`] when a run takes too long.
//!
//! The browser's runner gives each Test262 run a step budget inside the
//! interpreter. The public API has no step budget; what it has is the
//! `Terminator`, the embedder's way to stop a runtime from another thread
//! (phase-7.md, "Limits and stopping"). The shell uses that, with a time
//! limit, so an endless loop in a test ends the run instead of the process.

use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread::JoinHandle;
use std::time::Duration;

use clazel_js::Terminator;

/// A running watchdog. [`Watchdog::stop`] (or dropping it) ends it.
#[derive(Debug)]
pub struct Watchdog {
    disarm: Option<Sender<()>>,
    thread: Option<JoinHandle<bool>>,
}

impl Watchdog {
    /// Starts a thread that calls `terminator.terminate()` once `limit` has
    /// passed, unless the watchdog is stopped first. If no thread can be made,
    /// the watchdog does nothing.
    pub fn start(terminator: Terminator, limit: Duration) -> Watchdog {
        let (disarm, armed) = mpsc::channel::<()>();
        let thread = std::thread::Builder::new()
            .name("clazel-js-shell watchdog".into())
            .spawn(move || match armed.recv_timeout(limit) {
                Err(RecvTimeoutError::Timeout) => {
                    terminator.terminate();
                    true
                }
                // Stopped (the sender dropped) or told to stop.
                Ok(()) | Err(RecvTimeoutError::Disconnected) => false,
            })
            .ok();
        Watchdog {
            disarm: Some(disarm),
            thread,
        }
    }

    /// Stops the watchdog and says whether it fired.
    pub fn stop(mut self) -> bool {
        self.finish()
    }

    fn finish(&mut self) -> bool {
        drop(self.disarm.take());
        self.thread
            .take()
            .is_some_and(|t| t.join().unwrap_or(false))
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        self.finish();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stopped_in_time_it_does_not_fire() {
        let t = Terminator::default();
        let w = Watchdog::start(t.clone(), Duration::from_secs(60));
        assert!(!w.stop());
        assert!(!t.is_terminated());
    }

    #[test]
    #[cfg_attr(miri, ignore = "waits on a timer")]
    fn past_its_limit_it_terminates() {
        let t = Terminator::default();
        let w = Watchdog::start(t.clone(), Duration::from_millis(1));
        while !t.is_terminated() {
            std::thread::yield_now();
        }
        assert!(w.stop());
    }
}
