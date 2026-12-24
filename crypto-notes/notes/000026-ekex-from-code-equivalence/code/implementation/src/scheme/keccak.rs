//! SHAKE256 (FIPS 202), the transcript digest and the key hash.
use crate::sys;
use core::hint::black_box;

#[rustfmt::skip]
pub(crate) const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
pub(crate) const TURN: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
const RATE: usize = 136;

pub(crate) fn keccak(a: &mut [u64; 25]) {
    for rc in RC {
        let c: [u64; 5] = core::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let mut b = [0; 25];
        for i in 0..25 {
            b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(TURN[i]);
        }
        for i in 0..25 {
            a[i] = b[i] ^ !b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5];
        }
        a[0] ^= rc;
    }
}

#[derive(Clone)]
struct Sponge([u64; 25], usize);
impl Sponge {
    fn new(domain: u8) -> Sponge {
        let mut s = Sponge([0; 25], 0);
        s.take(&[domain]);
        s
    }
    fn take(&mut self, data: &[u8]) {
        for x in data {
            self.0[self.1 / 8] ^= (*x as u64) << (self.1 % 8 * 8);
            self.1 += 1;
            if self.1 == RATE {
                keccak(&mut self.0);
                self.1 = 0;
            }
        }
    }
    fn give<const N: usize>(mut self) -> [u8; N] {
        assert!(N <= RATE);
        self.0[self.1 / 8] ^= 0x1f << (self.1 % 8 * 8);
        self.0[16] ^= 1 << 63;
        keccak(&mut self.0);
        let out = core::array::from_fn(|i| (self.0[i / 8] >> (i % 8 * 8)) as u8);
        sys::wipe(&mut self.0);
        out
    }
}
/// The first N bytes of H(domain, parts).
pub(crate) fn xof<const N: usize>(domain: u8, parts: &[&[u8]]) -> [u8; N] {
    let mut s = Sponge::new(domain);
    parts.iter().for_each(|p| s.take(p));
    s.give()
}

const PIECE: usize = 8144;
/// The digest of the bytes that one party sent, for the known-answer vectors. Other builds only count the bytes.
pub(crate) struct Digest {
    root: Sponge,
    waiting: Vec<u8>,
    pieces: u64,
    pub(crate) length: u64,
}
impl Digest {
    pub(crate) fn new() -> Digest {
        Digest { root: Sponge::new(6), waiting: Vec::with_capacity(8 * PIECE), pieces: 0, length: 0 }
    }
    fn eight(root: &mut Sponge, pieces: &mut u64, data: &[u8]) {
        let mut a = [[0; 8]; 25];
        a[0] = core::array::from_fn(|l| 5 | (*pieces + l as u64) << 8);
        sys::absorb8(&mut a, 1, 16, data, 0, PIECE);
        for block in 1..60 {
            sys::keccak8(&mut a);
            sys::absorb8(&mut a, 0, 17 - block / 59, data, block * RATE - 8, PIECE);
        }
        a[16] = a[16].map(|x| x ^ (0x1f | 1 << 63));
        sys::keccak8(&mut a);
        (0..64).for_each(|i| root.take(&a[i % 8][i / 8].to_le_bytes()));
        *pieces += 8;
    }
    pub(crate) fn take(&mut self, mut data: &[u8]) {
        self.length += data.len() as u64;
        while cfg!(any(test, feature = "testing")) && !data.is_empty() {
            let n = data.len().min(8 * PIECE - self.waiting.len());
            if n == 8 * PIECE {
                Self::eight(&mut self.root, &mut self.pieces, data);
            } else {
                self.waiting.extend_from_slice(&data[..n]);
                if self.waiting.len() == 8 * PIECE {
                    Self::eight(&mut self.root, &mut self.pieces, &self.waiting);
                    self.waiting.clear();
                }
            }
            data = &data[n..];
        }
    }
    pub(crate) fn value(&self) -> [u8; 64] {
        let mut root = self.root.clone();
        for (i, piece) in self.waiting.chunks(PIECE).enumerate() {
            root.take(&xof::<64>(5, &[&(self.pieces + i as u64).to_le_bytes()[..7], piece]));
        }
        root.take(&self.length.to_le_bytes());
        root.give()
    }
}

/// Eight padded inputs of one block, word by word; the first 17 words of a are the output.
#[inline(always)]
fn hash8(input: &[[u64; 8]; 17], a: &mut [[u64; 8]; 25]) {
    *a = [[0; 8]; 25];
    a[..17].copy_from_slice(input);
    sys::keccak8(a);
}
/// The key hash of a padded input.
pub(crate) fn key_hash(input: &[u64; 17]) -> [u64; 17] {
    let (mut x, mut a) = (input.map(|x| [x; 8]), [[0; 8]; 25]);
    hash8(&x, &mut a);
    let hash = core::array::from_fn(|j| a[j][0]);
    sys::wipe(&mut a);
    sys::wipe(&mut x);
    hash
}

/// The next set of positions below n, by rising size and then in lexicographic order.
fn next_set(set: &mut Vec<usize>, n: usize) {
    let size = set.len();
    match (0..size).rev().find(|i| set[*i] + size < n + i) {
        Some(i) => (i..size).rev().for_each(|j| set[j] = set[i] + 1 + j - i),
        None => *set = (0..size + 1).collect(),
    }
}
/// The first key hash that begins with the tag, among the inputs with at most 'flips' of the listed bits changed, and the number of calls.
/// All sets are tried, and the result is selected by masks.
pub(crate) fn search(input: &[u64; 17], bits: &[usize], flips: usize, tag: &[u64]) -> (Option<[u64; 17]>, u64) {
    let (mut set, flips, mut done, mut start) = (Vec::<usize>::new(), flips.min(bits.len()), 0, input.map(|x| [x; 8]));
    let (mut x, mut a, mut kept, mut found) = (start, [[0; 8]; 25], [[0; 8]; 17], 0);
    while set.len() <= flips {
        x.copy_from_slice(&start);
        // Lanes after the last set repeat the empty set.
        for l in 0..8 {
            if set.len() <= flips {
                set.iter().for_each(|i| x[bits[*i] / 64][l] ^= 1 << (bits[*i] % 64));
                next_set(&mut set, bits.len());
                done += 1;
            }
        }
        hash8(&x, &mut a);
        let mut differ = [0; 8];
        for (a, t) in a.iter().zip(tag) {
            differ = black_box(core::array::from_fn(|l| differ[l] | a[l] ^ t));
        }
        let mut same = black_box(differ.map(|x| ((x | x.wrapping_neg()) >> 63).wrapping_sub(1)));
        for l in 0..8 {
            (same[l], found) = (same[l] & !found, found | same[l]);
        }
        for j in 0..17 {
            for l in 0..8 {
                kept[j][l] |= a[j][l] & same[l];
            }
        }
    }
    let hash = kept.map(|x| x.iter().fold(0, |s, x| s | x));
    [&mut start[..], &mut x, &mut a, &mut kept].into_iter().for_each(sys::wipe);
    ((black_box(found) != 0).then_some(hash), done)
}
