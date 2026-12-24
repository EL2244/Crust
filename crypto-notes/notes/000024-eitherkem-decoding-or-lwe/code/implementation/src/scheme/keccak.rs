//! Keccak-f\[1600\] on one state or eight, SHAKE256, SHA3-384 (FIPS 202) and the tree hash.
use crate::sys::{narrow, Cpu};
use core::array::from_fn;

pub(crate) const RATE: usize = 136;
pub(crate) const RC: [u64; 24] = {
    let (mut rc, mut r, mut n) = ([0; 24], 1u8, 0);
    while n < 24 * 7 {
        rc[n / 7] |= (r as u64 & 1) << ((1 << (n % 7)) - 1);
        (r, n) = ((r << 1) ^ ((r >> 7) * 0x71), n + 1);
    }
    rc
};

#[inline(always)]
#[rustfmt::skip]
fn round<const N: usize>(a: &[[u64; N]; 25], e: &mut [[u64; N]; 25], rc: u64) {
    for l in 0..N {
        macro_rules! five { ($x:ident => $e:expr) => { [{ let $x = 0; $e }, { let $x = 1; $e }, { let $x = 2; $e }, { let $x = 3; $e }, { let $x = 4; $e }] }; }
        let c = five!(x => a[x][l] ^ a[x + 5][l] ^ a[x + 10][l] ^ a[x + 15][l] ^ a[x + 20][l]);
        let d = five!(x => c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        // theta, rho and pi: (source, rotation) for each word of a row; then chi
        macro_rules! row { ($y:literal: $($from:literal $by:literal),*) => {
            let b = [$((a[$from][l] ^ d[$from % 5]).rotate_left($by)),*];
            _ = five!(x => e[$y + x][l] = b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]));
        }; }
        row!(0: 0 0, 6 44, 12 43, 18 21, 24 14);
        e[0][l] ^= rc;
        row!(5: 3 28, 9 20, 10 3, 16 45, 22 61);
        row!(10: 1 1, 7 6, 13 25, 19 8, 20 18);
        row!(15: 4 27, 5 36, 11 10, 17 15, 23 56);
        row!(20: 2 62, 8 55, 14 39, 15 41, 21 2);
    }
}
/// The permutation on N states side by side.
#[inline(always)]
pub(crate) fn permute<const N: usize>(s: &mut [[u64; N]; 25]) {
    #[repr(align(32))]
    struct Aligned<T>(T);
    let mut e = Aligned([[0; N]; 25]);
    for rc in RC.as_chunks::<2>().0 {
        round(s, &mut e.0, rc[0]);
        round(&e.0, s, rc[1]);
    }
}

/// The output of a sponge, read from its start. It lives on the stack, which the callers scrub.
pub(crate) struct Stream {
    cpu: Cpu,
    state: [[u64; 1]; 25],
    /// The next byte of the block.
    at: usize,
}
impl Stream {
    fn absorb(cpu: Cpu, rate: usize, suffix: u8, d: u8, parts: &[&[u8]]) -> Stream {
        let (mut state, mut at) = ([[0; 1]; 25], 0);
        for mut part in [&[d][..]].into_iter().chain(parts.iter().copied()) {
            while !part.is_empty() {
                let (now, later) = part.split_at(part.len().min(rate - at));
                add(&mut state, at, now);
                (at, part) = (at + now.len(), later);
                if at == rate {
                    cpu.keccak1(&mut state);
                    at = 0;
                }
            }
        }
        add(&mut state, at, &[suffix]);
        add(&mut state, rate - 1, &[0x80]);
        Stream { cpu, state, at: RATE }
    }
    /// Fills `out` with the next bytes.
    pub(crate) fn read(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.at == RATE {
                self.cpu.keccak1(&mut self.state);
                self.at = 0;
            }
            let (now, later) = out.split_at_mut(out.len().min(RATE - self.at));
            now.copy_from_slice(&narrow(self.state.as_flattened())[self.at..][..now.len()]);
            (self.at, out) = (self.at + now.len(), later);
        }
    }
    pub(crate) fn take<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        self.read(&mut out);
        out
    }
}
fn add(state: &mut [[u64; 1]; 25], at: usize, bytes: &[u8]) {
    crate::sys::narrow_mut::<u64, u8>(state.as_flattened_mut())[at..].iter_mut().zip(bytes).for_each(|(s, b)| *s ^= b)
}
/// X(d, parts) = SHAKE256(byte d | parts).
pub(crate) fn x(cpu: Cpu, d: u8, parts: &[&[u8]]) -> Stream {
    Stream::absorb(cpu, RATE, 0x1f, d, parts)
}
/// SHA3-384(byte d | parts).
pub(crate) fn sha3_384(cpu: Cpu, d: u8, parts: &[&[u8]]) -> [u8; 48] {
    Stream::absorb(cpu, 104, 0x06, d, parts).take()
}

/// Eight states of SHAKE256: entry `[i][l]` is word i of state l.
#[repr(align(64))]
pub(crate) struct States(pub [[u64; 8]; 25]);
impl States {
    /// Takes in eight inputs, word by word; the last word holds the byte 0x1f that ends them. Each further permutation gives a block.
    pub(crate) fn absorb(cpu: Cpu, words: impl Iterator<Item = [u64; 8]>) -> States {
        let (mut s, mut at) = (States([[0; 8]; 25]), 0);
        words.for_each(|word| {
            if at == RATE / 8 {
                cpu.keccak8(&mut s);
                at = 0;
            }
            s.0[at] = from_fn(|l| s.0[at][l] ^ word[l]);
            at += 1;
        });
        s.0[RATE / 8 - 1] = s.0[RATE / 8 - 1].map(|word| word ^ (1 << 63));
        s
    }
}
/// Tree(d, prefix, s), for a public string s.
pub(crate) fn tree(cpu: Cpu, d: u8, pid: u8, prefix: &[u8], s: &[u8]) -> Stream {
    let ((whole, rest), mut last) = (s.as_chunks::<64>(), [0; 64]);
    last[..rest.len()].copy_from_slice(rest);
    let heads = from_fn(|l| u64::from_le_bytes([d, pid, l as u8 + 1, 0, 0, 0, 0, 0]));
    let stripes = whole.iter().chain((!rest.is_empty()).then_some(&last)).map(|b| from_fn(|l| u64::from_le_bytes(b.as_chunks().0[l])));
    let mut states = States::absorb(cpu, [heads].into_iter().chain(stripes).chain([[0x1f; 8]]));
    cpu.keccak8(&mut states);
    let leaves: [u64; 64] = from_fn(|i| states.0[i % 8][i / 8]);
    x(cpu, d, &[&[pid, 0, 0, 0, 0, 0, 0], prefix, narrow(&leaves)])
}
