//! A document's response decoded as it arrives (phase-7.md item 7.17): the
//! `Body` frames of a commit, given to the page's parser a piece at a time
//! (`clazel-web`'s `Page::append_input`) instead of once the body is whole.
//!
//! Encoding §6† "decode" over a whole body is `clazel-encoding`'s
//! `hooks::decode::decode`: a byte order mark wins, then the encoding's
//! decoder runs over the rest in "replacement" mode. [`Decoder`] gives the
//! same code points a piece at a time. Tier 0 glue, tested against the
//! one-shot decode over every split of hostile inputs
//! (`decoding_in_pieces_is_decoding_whole`), not proven.
//!
//! Modelling choices (each listed):
//! - **A piece ends at a character.** Each decoder of this crate's
//!   encodings is in its initial state again after a whole character (or an
//!   error) of its input, so the bytes are decoded up to the last place
//!   where that holds ([`complete`]) and the rest waits for the next piece:
//!   UTF-8's lead byte whose sequence has not all arrived, UTF-16's odd byte
//!   and a lead surrogate at the end. The replacement encoding's decoder
//!   gives one U+FFFD for the whole input, so it waits for the end. The
//!   first piece decoded starts with the byte order mark, if any (the
//!   caller decodes nothing before it has three bytes or the end), and
//!   later pieces are decoded without looking for one.
//! - **A CR at the end of a piece waits** for the next: the parser
//!   preprocesses each piece on its own (HTML §13.2.3.5†, CR LF to LF), so a
//!   CR LF split between two pieces would be two newlines.
//! - **The resource header.** The content type and the encoding are decided
//!   from the first [`HEADER`] bytes (MIME Sniffing §5.2's 1445, more than
//!   the encoding prescan's 1024), or the whole body if it is shorter: the
//!   same decisions the whole body gives (`pipeline.rs`).

use clazel_encoding::labels::spec::Encoding;

/// The bytes the content type and the encoding are decided from: MIME
/// Sniffing §5.2's resource header, which holds the encoding prescan's 1024.
pub const HEADER: usize = 1445;

/// How many leading bytes of `bytes` are whole characters of `encoding`'s
/// decoder, after which it is in its initial state again (module docs).
pub fn complete(encoding: Encoding, bytes: &[u8]) -> usize {
    let len = bytes.len();
    match encoding {
        Encoding::Utf8 => {
            // The last byte that is not a continuation byte, within the
            // three before the end (a sequence is at most four bytes).
            let from = len.saturating_sub(3);
            for i in (from..len).rev() {
                let b = bytes.get(i).copied().unwrap_or(0);
                if (0x80..=0xBF).contains(&b) {
                    continue;
                }
                let needs = match b {
                    0xC2..=0xDF => 1,
                    0xE0..=0xEF => 2,
                    0xF0..=0xF4 => 3,
                    // ASCII, or a byte no sequence starts with: the decoder
                    // is done with it.
                    _ => 0,
                };
                return if len.saturating_sub(i).saturating_sub(1) < needs {
                    i
                } else {
                    len
                };
            }
            len
        }
        Encoding::Utf16Be | Encoding::Utf16Le => {
            let even = len & !1;
            let unit = |i: usize| -> u16 {
                let a = bytes.get(i).copied().unwrap_or(0);
                let b = bytes.get(i.saturating_add(1)).copied().unwrap_or(0);
                if encoding == Encoding::Utf16Be {
                    u16::from_be_bytes([a, b])
                } else {
                    u16::from_le_bytes([a, b])
                }
            };
            if even >= 2 && (0xD800..=0xDBFF).contains(&unit(even.saturating_sub(2))) {
                even.saturating_sub(2)
            } else {
                even
            }
        }
        Encoding::Replacement => 0,
        _ => len,
    }
}

/// `encoding`'s decoder over `bytes`, in "replacement" mode, without the
/// byte order mark check (a piece after the first). `None` for an encoding
/// with no decoder here.
fn decode_piece(encoding: Encoding, bytes: &[u8]) -> Option<Vec<u32>> {
    use clazel_encoding::{replacement, single_byte, utf8, utf16, x_user_defined};
    if !clazel_encoding::hooks::decode::has_decoder_exec(encoding) {
        return None;
    }
    Some(match encoding {
        Encoding::Utf8 => utf8::decode::decode_without_bom(bytes),
        Encoding::Replacement => replacement::decode::decode(bytes),
        Encoding::Utf16Be => utf16::decode::decode(true, bytes),
        Encoding::Utf16Le => utf16::decode::decode(false, bytes),
        Encoding::XUserDefined => x_user_defined::decode::decode(bytes),
        e => single_byte::decode::decode(e, bytes),
    })
}

/// A response's bytes, decoded a piece at a time with one encoding.
#[derive(Debug)]
pub struct Decoder {
    encoding: Encoding,
    /// Nothing has been decoded yet: the next piece starts the input.
    first: bool,
    /// Bytes that arrived and are not decoded yet.
    held: Vec<u8>,
    /// A CR decoded at the end of the last piece, not given out yet.
    cr: bool,
}

impl Decoder {
    /// A decoder for `encoding`, which must have a decoder here.
    pub fn new(encoding: Encoding) -> Decoder {
        Decoder {
            encoding,
            first: true,
            held: Vec::new(),
            cr: false,
        }
    }

    /// The code points `bytes`, the next bytes of the response, complete.
    pub fn push(&mut self, bytes: &[u8]) -> Vec<u32> {
        self.held.extend_from_slice(bytes);
        // The byte order mark is three bytes at most.
        if self.first && self.held.len() < 3 {
            return Vec::new();
        }
        let n = complete(self.encoding, &self.held);
        if n == 0 {
            return Vec::new();
        }
        let rest = self.held.split_off(n);
        let piece = core::mem::replace(&mut self.held, rest);
        let out = self.decode(&piece);
        self.hold_cr(out, false)
    }

    /// The response has ended: whatever is left, decoded.
    pub fn finish(&mut self) -> Vec<u32> {
        let piece = core::mem::take(&mut self.held);
        let out = if piece.is_empty() && !self.first {
            Vec::new()
        } else {
            self.decode(&piece)
        };
        self.hold_cr(out, true)
    }

    fn decode(&mut self, piece: &[u8]) -> Vec<u32> {
        let out = if self.first {
            clazel_encoding::hooks::decode::decode(piece, self.encoding)
        } else {
            decode_piece(self.encoding, piece)
        };
        self.first = false;
        out.unwrap_or_default()
    }

    /// The CR held from the last piece goes first, and one at the end of
    /// this piece is held, unless this is the last.
    fn hold_cr(&mut self, mut out: Vec<u32>, last: bool) -> Vec<u32> {
        if core::mem::take(&mut self.cr) {
            out.insert(0, 0x0D);
        }
        if !last && out.last() == Some(&0x0D) {
            out.pop();
            self.cr = true;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::{Decoder, complete};
    use clazel_encoding::labels::spec::Encoding;

    /// The decoded pieces of `bytes` cut at `cuts`, joined.
    fn in_pieces(encoding: Encoding, bytes: &[u8], cuts: &[usize]) -> Vec<u32> {
        let mut d = Decoder::new(encoding);
        let mut out = Vec::new();
        let mut at = 0;
        for &c in cuts {
            let c = c.min(bytes.len()).max(at);
            out.extend(d.push(bytes.get(at..c).unwrap_or_default()));
            at = c;
        }
        out.extend(d.push(bytes.get(at..).unwrap_or_default()));
        out.extend(d.finish());
        out
    }

    /// Every split of each input into two or three pieces decodes as the
    /// whole body does (CRs aside, which a split never changes here: they
    /// are only held, not dropped).
    #[test]
    fn decoding_in_pieces_is_decoding_whole() {
        let inputs: &[(Encoding, &[u8])] = &[
            (Encoding::Utf8, "a\u{e9}\u{20ac}\u{1F600}b\r\nc".as_bytes()),
            (
                Encoding::Utf8,
                b"\xEF\xBB\xBFx\xE2\x82\xF0\x9F\x98y\xC3\x28\xE0\x80\xED\xA0\x80\xF4\x90",
            ),
            (Encoding::Utf8, b"\xEF\xBB\xBF\xEF\xBB\xBFz\xC2"),
            (
                Encoding::Utf16Le,
                b"\xFF\xFEa\x00=\xD8\x00\xDEb\x00\x00\xD8c\x00\x00\xDCd",
            ),
            (Encoding::Utf16Be, b"\x00a\xD8=\xDE\x00\xDC\x00\x00b\xD8"),
            (Encoding::Windows1252, b"caf\xE9 \x80\x81\r\n"),
            (Encoding::XUserDefined, b"\x00\x7F\x80\xFF"),
            (Encoding::Replacement, b"anything"),
            (Encoding::Utf8, b""),
            (Encoding::Utf8, b"\r"),
        ];
        for &(encoding, bytes) in inputs {
            let whole = clazel_encoding::hooks::decode::decode(bytes, encoding).unwrap_or_default();
            let n = bytes.len();
            for i in 0..=n {
                assert_eq!(
                    in_pieces(encoding, bytes, &[i]),
                    whole,
                    "{encoding:?} {bytes:?} at {i}"
                );
                for j in i..=n {
                    assert_eq!(
                        in_pieces(encoding, bytes, &[i, j]),
                        whole,
                        "{encoding:?} {bytes:?} at {i}, {j}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_piece_ends_at_a_character() {
        assert_eq!(complete(Encoding::Utf8, b"ab\xE2\x82"), 2);
        assert_eq!(complete(Encoding::Utf8, b"ab\xE2\x82\xAC"), 5);
        assert_eq!(complete(Encoding::Utf8, b"\x80\x80\x80\x80"), 4);
        assert_eq!(complete(Encoding::Utf16Le, b"a\x00\x3D"), 2);
        assert_eq!(complete(Encoding::Utf16Le, b"a\x00\x3D\xD8"), 2);
        assert_eq!(complete(Encoding::Replacement, b"abc"), 0);
        assert_eq!(complete(Encoding::Windows1252, b"abc"), 3);
    }

    /// A CR at the end of a piece waits for the next, so a CR LF split
    /// between them reaches the parser as one piece.
    #[test]
    fn a_cr_waits_for_the_next_piece() {
        let mut d = Decoder::new(Encoding::Utf8);
        assert_eq!(d.push(b"abc\r"), vec![0x61, 0x62, 0x63]);
        assert_eq!(d.push(b"\nd"), vec![0x0D, 0x0A, 0x64]);
        assert_eq!(d.push(b"\r"), Vec::<u32>::new());
        assert_eq!(d.finish(), vec![0x0D]);
    }
}
