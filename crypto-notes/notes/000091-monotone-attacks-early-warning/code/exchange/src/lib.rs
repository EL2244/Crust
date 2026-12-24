//! Key exchange from decoding a random linear code mod 65521, secure against an eavesdropper. See SPEC.md.
pub mod errors;
pub mod keccak;
pub mod kem;
pub mod matrix;
pub mod protocol;
pub mod reed_solomon;
pub mod wipe;
use keccak::Stream;

pub const Q: u32 = 65521;

#[derive(Clone, Copy)]
pub struct Params {
    pub name: &'static str,
    /// The matrix is k by k; k is a multiple of 64.
    pub k: usize,
    /// Errors in an error vector, fewer than 512.
    pub t: usize,
    /// Error vectors of each party (J).
    pub j: usize,
    /// The prime of the secret polynomial (M).
    pub m: u32,
    /// Its number of coefficients (K).
    pub coefficients: usize,
}

/// The parameters of the paper.
pub const FULL: Params = Params { name: "fixed-128", k: 32768, t: 384, j: 15, m: 757, coefficients: 16 };
/// Insecure, for tests.
pub const TOY: Params = Params { name: "fixed-toy", k: 1024, t: 68, ..FULL };

pub enum Label {
    Matrix = 1,
    RecipientSecrets,
    PublicKey,
    SenderSecrets,
    Transcript,
    TagAndKey,
}

impl Params {
    pub fn prefix(&self, label: Label) -> Vec<u8> {
        let k = self.k as u32;
        let numbers =
            [label as u32, 0, k & 0xffff, k >> 16, self.t as u32, self.j as u32, self.m, self.coefficients as u32];
        [&b"exchange"[..], &pack(&numbers)].concat()
    }

    pub fn hash(&self, label: Label, parts: &[&[u8]]) -> Stream {
        let mut input = self.prefix(label);
        parts.iter().for_each(|part| input.extend_from_slice(part));
        Stream::new(input)
    }

    pub fn public_key_bytes(&self) -> usize {
        32 + 2 * self.k * self.j
    }

    pub fn ciphertext_bytes(&self) -> usize {
        2 * self.k * self.j + 2 * self.j * self.j + 64
    }

    pub fn polynomial(&self, coins: &mut Stream) -> Vec<u32> {
        (0..self.coefficients).map(|_| coins.below(self.m)).collect()
    }
}

pub fn pack(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|&x| (x as u16).to_le_bytes()).collect()
}

pub fn unpack(bytes: &[u8]) -> Vec<u32> {
    bytes.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]]) as u32 % Q).collect()
}

/// All ones if a < b, else zero. black_box discourages the compiler from making a branch of it.
pub fn mask_less(a: u32, b: u32) -> u32 {
    std::hint::black_box(((a as i64 - b as i64) >> 63) as u32)
}

pub fn mask_eq(a: u32, b: u32) -> u32 {
    mask_less(a ^ b, 1)
}

pub fn select(mask: u32, yes: u32, no: u32) -> u32 {
    no ^ mask & (yes ^ no)
}

/// Arithmetic mod a prime below 2^15, with no division instruction on the data.
#[derive(Clone, Copy)]
pub struct Field {
    pub m: u32,
    reciprocal: u64,
}

impl Field {
    pub fn new(m: u32) -> Self {
        Field { m, reciprocal: u64::MAX / m as u64 + 1 }
    }

    pub fn reduce(self, x: u32) -> u32 {
        (self.reciprocal.wrapping_mul(x as u64) as u128 * self.m as u128 >> 64) as u32
    }

    pub fn inverse(self, x: u32) -> u32 {
        (0..15)
            .rev()
            .fold(1, |r, bit| self.reduce(self.reduce(r * r) * if (self.m - 2) >> bit & 1 == 1 { x } else { 1 }))
    }

    pub fn evaluate(self, poly: &[u32], x: u32) -> u32 {
        poly.iter().rev().fold(0, |r, &c| self.reduce(r * x + c))
    }
}
