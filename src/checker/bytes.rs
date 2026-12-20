//! Byte array literals, kept as the lowercase hexadecimal text exports carry.

use std::fmt::Write;

pub(crate) fn valid(hex: &str) -> bool {
    hex.len().is_multiple_of(2) && hex.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

pub(crate) fn len(hex: &str) -> usize {
    hex.len() / 2
}

pub(crate) fn iter(hex: &str) -> impl DoubleEndedIterator<Item = u8> + '_ {
    let nibble = |c: u8| (c as char).to_digit(16).unwrap_or(0) as u8;
    let (pairs, _) = hex.as_bytes().as_chunks::<2>();
    pairs.iter().map(move |p| nibble(p[0]) << 4 | nibble(p[1]))
}

pub(crate) fn get(hex: &str, i: usize) -> Option<u8> {
    iter(hex).nth(i)
}

pub(crate) fn of_utf8(s: &str) -> String {
    of_bytes(s.as_bytes())
}

pub(crate) fn of_bytes(bytes: &[u8]) -> String {
    bytes
        .iter()
        .fold(String::with_capacity(2 * bytes.len()), |mut h, b| {
            let _ = write!(h, "{b:02x}");
            h
        })
}
