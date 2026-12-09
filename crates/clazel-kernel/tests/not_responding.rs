//! The "this page stopped responding" notice (phase-7.md 7.0(g)), through the
//! exec kernel as the host drives it: the host's `RendererUnresponsive` shows
//! the notice only for a visible tab (one the host has sized), changes no
//! state, and never kills. `theorem_not_responding` says so for every state;
//! these check the cases the plan names.

mod support;

use clazel_ipc::message::codec::Msg;
use clazel_kernel::exec::records::EventRecord;
use support::{Kernel, Out};

fn tab(kernel: &mut Kernel, url: &str) -> u64 {
    let (id, _) = kernel.open_tab(url, "");
    id.unwrap_or(u64::MAX)
}

fn size(kernel: &mut Kernel, tab: u64) {
    kernel.event(&EventRecord::Resize {
        tab,
        width: 800,
        height: 600,
        scale: 1,
    });
}

fn unresponsive(kernel: &mut Kernel, id: u64) -> Vec<Out> {
    kernel.event(&EventRecord::RendererUnresponsive { id })
}

#[test]
fn a_visible_tab_shows_the_notice_and_nothing_else_happens() {
    let mut k = Kernel::new();
    let shown = tab(&mut k, "https://a.test/");
    let other = tab(&mut k, "https://b.test/");
    size(&mut k, shown);
    size(&mut k, other);
    assert_eq!(unresponsive(&mut k, shown), vec![Out::NotResponding(shown)]);
    // Asked again (the user chose to wait, and the page is still stuck).
    assert_eq!(unresponsive(&mut k, shown), vec![Out::NotResponding(shown)]);
    // The other tab is not touched: its renderer still answers.
    assert_eq!(unresponsive(&mut k, other), vec![Out::NotResponding(other)]);
}

#[test]
fn a_background_tab_shows_no_notice() {
    let mut k = Kernel::new();
    let background = tab(&mut k, "https://a.test/");
    assert_eq!(unresponsive(&mut k, background), vec![]);
}

#[test]
fn an_ended_renderer_shows_no_notice() {
    let mut k = Kernel::new();
    let id = tab(&mut k, "https://a.test/");
    size(&mut k, id);
    k.event(&EventRecord::RendererExited { id });
    assert_eq!(unresponsive(&mut k, id), vec![]);
    assert_eq!(unresponsive(&mut k, u64::MAX), vec![]);
}

#[test]
fn a_renderers_own_frame_never_shows_the_notice() {
    let mut k = Kernel::new();
    let id = tab(&mut k, "https://a.test/");
    size(&mut k, id);
    let title = Msg::Title {
        title: b"this page stopped responding".to_vec(),
    };
    let out = k.send(id, &title);
    assert!(!out.iter().any(|o| matches!(o, Out::NotResponding(_))));
}
