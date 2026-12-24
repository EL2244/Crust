//! SHAKE256 (FIPS 202) and the functions built on it in Section 7.4 of the paper.
use core::array::from_fn;

const RATE: usize = 136;
#[rustfmt::skip]
const RHO: [u32; 25] = [
     0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14,
];
#[rustfmt::skip]
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
/// Keccak-f\[1600\], FIPS 202, sections 3.2 to 3.4. Lane (x, y) is `a[x + 5 * y]`.
fn permute(a: &mut [u64; 25]) {
    for rc in RC {
        let c: [u64; 5] = from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let d: [u64; 5] = from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        let b: [u64; 25] = from_fn(|i| {
            let (x, y) = (i % 5, i / 5); // theta, rho, pi
            let u = (x + 3 * y) % 5;
            (a[u + 5 * x] ^ d[u]).rotate_left(RHO[u + 5 * x])
        });
        *a = from_fn(|i| b[i] ^ (!b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5])); // chi
        a[0] ^= rc; // iota
    }
}
/// Incremental SHAKE256.
#[derive(Default)]
pub struct Sponge {
    a: [u64; 25],
    at: usize,
}
impl Sponge {
    fn add(&mut self, i: usize, b: u8) {
        self.a[i / 8] ^= (b as u64) << (8 * (i % 8))
    }
    pub fn absorb(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            let now;
            (now, input) = input.split_at(input.len().min(RATE - self.at));
            for (i, &b) in (self.at..).zip(now) {
                self.add(i, b)
            }
            self.at = (self.at + now.len()) % RATE;
            if self.at == 0 {
                permute(&mut self.a)
            }
        }
    }
    /// Ends the input.
    pub fn close(&mut self) {
        self.add(self.at, 0x1f);
        self.add(RATE - 1, 0x80);
        self.at = 0
    }
    /// The next bytes of the output.
    pub fn fill(&mut self, out: &mut [u8]) {
        for o in out {
            if self.at == 0 {
                permute(&mut self.a)
            }
            *o = (self.a[self.at / 8] >> (8 * (self.at % 8))) as u8;
            self.at = (self.at + 1) % RATE
        }
    }
    pub fn squeeze(mut self, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        self.close();
        self.fill(&mut out);
        out
    }
}
/// The first len bytes of SHAKE256([k, x] || y).
pub fn hash(k: u8, set: u8, x: &[&[u8]], y: &[&[u8]], len: usize) -> Vec<u8> {
    let (mut s, mut b) = (Sponge::default(), [&b"eKEM-code-equiv"[..], &[k, set], &x.concat()].concat());
    assert!(b.len() <= 128);
    b.resize(128, 0);
    [&b[..]].iter().chain(y).for_each(|y| s.absorb(y));
    s.squeeze(len)
}
/// Tree_k(x, y): the hashes of 64 pieces of y of equal length.
pub fn pieces(k: u8, set: u8, x: &[u8], y: &[u8]) -> Vec<u8> {
    let l = y.len().div_ceil(64);
    let piece = |i: usize| &y[y.len().min(i * l)..y.len().min(i * l + l)];
    (0..64).flat_map(|i| hash(k, set, &[x, &[i as u8]], &[piece(i), &vec![0; l - piece(i).len()]], 272)).collect()
}
/// The first len bytes of Stream_k(x || y).
pub fn stream(k: u8, set: u8, x: &[u8], y: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len + RATE);
    (0..len.div_ceil(RATE) as u64).for_each(|i| out.extend(hash(k, set, &[x, y, &i.to_le_bytes()], &[], RATE)));
    out.truncate(len);
    out
}
