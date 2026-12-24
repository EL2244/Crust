//! The encoding of an object: a list of bits, held as masks, and a list of symbols. Only `split` and `bits` branch on the content.
use crate::field::{zero, Field};

/// Hexadecimal digits, with no table.
pub fn hex(b: &[u8]) -> String {
    b.iter().flat_map(|v| [v >> 4, v & 15]).map(|v| ((v + 48 + (39 & !zero((v as usize + 6) >> 4))) & 127) as char).collect()
}
pub fn size((bits, symbols): (usize, usize)) -> usize {
    bits.div_ceil(8) + 2 * symbols.div_ceil(3)
}
pub fn write(f: Field, bits: &[u8], symbols: &[u8], out: &mut Vec<u8>) {
    out.extend(bits.chunks(8).map(|c| c.iter().zip(0..).fold(0, |s, (x, j)| s | x & 1 << j)));
    out.extend(symbols.chunks(3).flat_map(|c| c.iter().rfold(0, |s, &a| s * f.p as u16 + a as u16).to_le_bytes()))
}
/// The three lowest digits in base p of a two-byte integer, and its quotient by p^3.
#[inline(always)]
pub fn three(f: Field, x: &[u8]) -> ([u8; 3], u16) {
    let (q, a) = f.divide(u16::from_le_bytes([x[0], x[1]]));
    let (q, b) = f.divide(q);
    let (q, c) = f.divide(q);
    ([a, b, c], q)
}
/// The bits, the symbols, and a mask that is set if the bytes are valid.
pub fn read(f: Field, x: &[u8], (bits, symbols): (usize, usize)) -> (Vec<u8>, Vec<u8>, u8) {
    let ((x, y), mut over) = (x[..size((bits, symbols))].split_at(bits.div_ceil(8)), 0);
    let (mut x, mut s): (Vec<u8>, _) =
        ((0..8 * x.len()).map(|k| (x[k / 8] >> (k % 8) & 1).wrapping_neg()).collect(), vec![0; y.len() / 2 * 3]);
    for (s, y) in s.chunks_exact_mut(3).zip(y.chunks_exact(2)) {
        let (y, q) = three(f, y);
        s.copy_from_slice(&y);
        over |= q
    }
    let valid = zero(x.drain(bits..).chain(s.drain(symbols..)).fold(over, |d, x| d | x as u16) as usize);
    (x, s, valid)
}
/// The indices below n whose bit is set, and the other indices. For public lists only.
pub fn split(bits: &[u8], n: usize) -> (Vec<usize>, Vec<usize>) {
    (0..n).partition(|&j| bits.get(j).is_some_and(|x| *x != 0))
}
pub fn bits(on: &[usize], n: usize) -> Vec<u8> {
    (0..n).map(|j| 255 * on.binary_search(&j).is_ok() as u8).collect()
}
