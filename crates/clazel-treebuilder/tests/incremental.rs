//! The incremental driver (`exec::incremental`, Phase 7 item 7.15) as a
//! script host drives it: pausing for "prepare the script element",
//! inserting text at the insertion point as `document.write` does, and a
//! script-created parser that waits for its explicit "EOF" character. The
//! scripts themselves are `clazel-web`'s; here the host's edits are made by
//! hand, with the trees the html5lib `scripted_webkit01.dat` cases give.

#[path = "support/dump.rs"]
mod dump;

use clazel_treebuilder::exec::incremental::{Incremental, Pause};
use clazel_treebuilder::exec::types::{EncFnsExec, ExecAction};

struct NoEnc;

impl EncFnsExec for NoEnc {
    fn get_an_encoding(&self, _label: &[u32]) -> Option<u64> {
        None
    }

    fn extract_from_meta(&self, _content: &[u32]) -> Option<Vec<u32>> {
        None
    }
}

fn u32s(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

/// Pumps until the next `ScriptReady`, the insertion point or the stop.
fn next(p: &mut Incremental) -> Pause {
    loop {
        match p.pump(&NoEnc) {
            Pause::Actions(a) if !a.iter().any(|x| matches!(x, ExecAction::ScriptReady(_))) => {}
            other => return other,
        }
    }
}

fn tree(p: &Incremental) -> String {
    dump::dump_children(&p.parser().arena, 0)
}

/// `1<script>document.write("2")</script>3` (scripted_webkit01.dat case 0):
/// the parser pauses after `</script>`, the "script" inserts "2" at the
/// insertion point (just before "3"), the parser runs to the insertion
/// point, the insertion point becomes undefined again, and the rest is
/// parsed.
#[test]
fn a_write_is_parsed_before_the_rest() {
    let mut p = Incremental::new(Vec::new(), true, false, &u32s("1<script>x</script>3"), true);
    assert!(matches!(next(&mut p), Pause::Actions(_)));
    let old = p.insertion_point();
    p.set_insertion_point_to_next();
    assert!(p.insert(&u32s("2")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    p.set_insertion_point(old);
    assert!(matches!(next(&mut p), Pause::Stopped));
    assert_eq!(
        tree(&p),
        "| <html>\n|   <head>\n|   <body>\n|     \"1\"\n|     <script>\n|       \"x\"\n|     \"23\"\n"
    );
}

/// Two writes in one script: the second goes after the first (the
/// insertion point moved past the first's text), and a tag split across
/// them is one tag, since the tokenizer waits at the insertion point.
#[test]
fn writes_follow_one_another_and_a_tag_may_span_them() {
    let mut p = Incremental::new(Vec::new(), true, false, &u32s("<script>x</script>!"), true);
    assert!(matches!(next(&mut p), Pause::Actions(_)));
    p.set_insertion_point_to_next();
    assert!(p.insert(&u32s("<b")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    assert!(p.insert(&u32s(">bold</b>")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    p.set_insertion_point(None);
    assert!(matches!(next(&mut p), Pause::Stopped));
    assert_eq!(
        tree(&p),
        "| <html>\n|   <head>\n|     <script>\n|       \"x\"\n|   <body>\n|     <b>\n|       \"bold\"\n|     \"!\"\n"
    );
}

/// With the insertion point undefined there is nowhere to write.
#[test]
fn no_insertion_point_no_write() {
    let mut p = Incremental::new(Vec::new(), true, false, &u32s("a"), true);
    assert!(!p.insert(&u32s("b")));
    assert!(matches!(next(&mut p), Pause::Stopped));
}

/// A script-created parser (`document.open`): its input is not closed, so
/// the tokenizer waits at the end of what was written, and only the
/// explicit "EOF" character (`document.close`) ends the document.
#[test]
fn a_script_created_parser_waits_for_close() {
    let mut p = Incremental::new(Vec::new(), true, false, &[], false);
    p.set_insertion_point_to_next();
    assert!(p.insert(&u32s("<p>one")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    assert!(!p.stopped());
    assert!(p.insert(&u32s(" two")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    p.close();
    p.set_insertion_point(None);
    assert!(matches!(next(&mut p), Pause::Stopped));
    assert_eq!(
        tree(&p),
        "| <html>\n|   <head>\n|   <body>\n|     <p>\n|       \"one two\"\n"
    );
}

/// Newlines in written text are normalized (§13.2.3.5), CR LF to LF.
#[test]
fn written_text_is_preprocessed() {
    let mut p = Incremental::new(Vec::new(), true, false, &[], false);
    p.set_insertion_point_to_next();
    assert!(p.insert(&u32s("<pre>")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    assert!(p.insert(&u32s("a\r\nb\rc")));
    p.close();
    p.set_insertion_point(None);
    assert!(matches!(next(&mut p), Pause::Stopped));
    assert_eq!(
        tree(&p),
        "| <html>\n|   <head>\n|   <body>\n|     <pre>\n|       \"a\nb\nc\"\n"
    );
}

/// The document lent to a "script" between two pumps and taken back: what
/// the script inserted stays, and the parser goes on inserting into the
/// element it left open (`<p>`, which the script moved out of the body).
#[test]
fn a_lent_document_is_taken_back_with_the_scripts_changes() {
    use clazel_dom::exec::ExecKind;
    let mut p = Incremental::new(
        Vec::new(),
        true,
        false,
        &u32s("<p>a<script>x</script>b"),
        true,
    );
    assert!(matches!(next(&mut p), Pause::Actions(_)));
    let (mut lent, mut arena) = p.lend();
    lent.set_insertion_point_to_next();
    // The "script": a comment appended to the document, and the open `<p>`
    // moved into a new detached `div`.
    let c = arena
        .create(ExecKind::Comment { data: u32s("s") })
        .unwrap_or_default();
    arena.append(0, c);
    let div = arena
        .create(ExecKind::Element {
            namespace: Some(clazel_dom::spec::Namespace::Html),
            prefix: None,
            local_name: u32s("div"),
            attributes: Vec::new(),
            template_contents: None,
            form_owner: None,
        })
        .unwrap_or_default();
    let body = arena.children(1).get(1).copied().unwrap_or_default();
    let para = arena.children(body).first().copied().unwrap_or_default();
    arena.append(div, para);
    let taken = lent.give_back(arena);
    assert!(
        taken.is_ok(),
        "a document the DOM's operations changed is taken back"
    );
    let Ok(mut p) = taken else { return };
    p.set_insertion_point(None);
    assert!(matches!(next(&mut p), Pause::Stopped));
    assert_eq!(tree(&p), "| <html>\n|   <head>\n|   <body>\n| <!-- s -->\n");
    assert_eq!(
        dump::dump_children(&p.parser().arena, div),
        "| <p>\n|   \"a\"\n|   <script>\n|     \"x\"\n|   \"b\"\n"
    );
}

/// A document the parse state does not fit is refused, and handed back with
/// the parser still lent: here an attribute with a namespace on an HTML
/// element, which the parser never makes.
#[test]
fn a_document_that_breaks_the_invariant_is_refused() {
    use clazel_dom::exec::ExecAttr;
    let mut p = Incremental::new(
        Vec::new(),
        true,
        false,
        &u32s("<p>a<script>x</script>b"),
        true,
    );
    assert!(matches!(next(&mut p), Pause::Actions(_)));
    let (lent, mut arena) = p.lend();
    arena.append_attribute(
        1,
        ExecAttr {
            namespace: Some(clazel_dom::spec::Namespace::XLink),
            prefix: Some(u32s("xlink")),
            local_name: u32s("href"),
            value: u32s("x"),
        },
    );
    let refused = lent.give_back(arena);
    assert!(
        refused.is_err(),
        "an HTML element with a namespaced attribute is refused"
    );
    let Err((lent, arena)) = refused else { return };
    assert!(!lent.stopped());
    assert!(arena.len() > 1);
}

/// A document's response arriving in pieces (item 7.17): each piece is
/// appended to the end of the input stream, a tag or a character reference
/// split between two pieces is read whole (the tokenizer stops `LOOKAHEAD`
/// characters short of the end until the input is closed), and the parser
/// stops only after the explicit "EOF" character.
#[test]
fn a_response_in_pieces_is_parsed_as_it_arrives() {
    let pieces = ["<p>a &not", "in; b <scr", "ipt>x</script>", " c"];
    let mut p = Incremental::new(Vec::new(), true, false, &[], false);
    let mut scripts = 0;
    for piece in pieces {
        assert!(p.append(&u32s(piece)));
        loop {
            let pause = p.pump(&NoEnc);
            assert!(!matches!(pause, Pause::Stopped), "stopped before the end");
            match pause {
                Pause::InsertionPoint | Pause::Stopped => break,
                Pause::Actions(a) => {
                    scripts = a
                        .iter()
                        .filter(|x| matches!(x, ExecAction::ScriptReady(_)))
                        .count()
                        .saturating_add(scripts);
                }
            }
        }
        assert!(!p.stopped());
    }
    // Everything has arrived, but the end is not known yet: the script has
    // not been reached (it is within `LOOKAHEAD` of the end).
    assert_eq!(scripts, 0);
    p.close();
    assert!(
        !p.append(&u32s("late")),
        "nothing is appended after the end"
    );
    loop {
        let pause = p.pump(&NoEnc);
        assert!(
            !matches!(pause, Pause::InsertionPoint),
            "a closed input does not wait"
        );
        match pause {
            Pause::Stopped | Pause::InsertionPoint => break,
            Pause::Actions(a) => {
                scripts = a
                    .iter()
                    .filter(|x| matches!(x, ExecAction::ScriptReady(_)))
                    .count()
                    .saturating_add(scripts);
            }
        }
    }
    assert_eq!(scripts, 1);
    assert_eq!(
        tree(&p),
        "| <html>\n|   <head>\n|   <body>\n|     <p>\n|       \"a \u{2209} b \"\n|       <script>\n|         \"x\"\n|       \" c\"\n"
    );
}

/// A long response: the parser reaches a script as soon as `LOOKAHEAD`
/// characters have arrived after it, before the response ends.
#[test]
fn a_script_runs_before_the_response_ends() {
    let mut p = Incremental::new(Vec::new(), true, false, &[], false);
    assert!(p.append(&u32s("<script>x</script>")));
    assert!(matches!(next(&mut p), Pause::InsertionPoint));
    assert!(p.append(&u32s(&"y".repeat(64))));
    assert!(matches!(next(&mut p), Pause::Actions(_)));
    assert!(!p.stopped());
}
