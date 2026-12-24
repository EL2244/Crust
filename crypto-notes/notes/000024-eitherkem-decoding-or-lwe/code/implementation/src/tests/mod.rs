//! Helpers for the tests. The files in vectors/ come from the second implementation, which shares no code with this crate.
mod kem;
mod lwe;
mod secrets;

use crate::keys::sealed::Sealed;
use crate::scheme::encryption::{check, decode, dot, pack, reduce, replace, sample, sort, unpack};
use crate::scheme::keccak::{sha3_384, tree, x, Stream};
use crate::scheme::lwe::{Public, Secret};
use crate::scheme::{combination, differ, selftest, How, Plan, HEAD, LB, MESSAGE, SALT, SEED};
use crate::sys::{narrow, narrow_mut, Cpu};
use crate::*;
use core::array::from_fn;

type L1 = EitherKem1;
type L3 = EitherKem3;
type L5 = EitherKem5;
const O: Options = Options { memory: Memory::BestEffort, backend: Backend::Avx512, threads: 1 };
const PLANS: [&Plan; 3] = [L1::PLAN, L3::PLAN, L5::PLAN];
/// Where pk2 and c2 start at level 1.
const PK2: usize = L1::PUBLIC_KEY_BYTES - L1::PLAN.pk();
const C2: usize = L1::CIPHERTEXT_BYTES - L1::PLAN.ct();
/// The parts of a stored key: ShannonKEM's, sigma2, the check value.
const SK1: usize = 80;
const TAIL: usize = 128;

/// The backends of this processor, the best first.
fn backends() -> Vec<Options> {
    let mut all = Vec::from([Backend::Avx512, Backend::Avx2, Backend::Portable].map(|backend| Options { backend, ..O }));
    all.dedup_by_key(|o| Cpu::new(o.backend));
    all
}
fn stream(d: u8, parts: &[&[u8]]) -> Stream {
    x(Cpu::new(O.backend), d, parts)
}
fn read(stream: &mut Stream, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    stream.read(&mut out);
    out
}
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
fn short(bytes: &[u8]) -> String {
    hex(&stream(13, &[bytes]).take::<16>())
}
fn packed(numbers: &[i16]) -> Vec<u8> {
    let mut out = vec![0; numbers.len() / 8 * 13];
    pack(numbers, &mut out);
    out
}
fn flipped(bytes: &[u8], at: usize) -> Vec<u8> {
    let mut bytes = bytes.to_vec();
    bytes[at] ^= 1;
    bytes
}
/// The fields that follow `head`, for each line that starts with it. There must be one.
fn lines(head: &str) -> Vec<Vec<&'static str>> {
    let all = [include_str!("../../vectors/kem.txt"), include_str!("../../vectors/parts.txt")].into_iter().flat_map(str::lines);
    let found: Vec<_> = all.filter_map(|line| Some(line.strip_prefix(head)?.strip_prefix(' ')?.split(' ').collect())).collect();
    assert!(!found.is_empty(), "no line starts with {head}");
    found
}
/// Entropy inputs from a list; then, or from `fail` on, an error.
struct Listed {
    inputs: Vec<[u8; DRAW_BYTES]>,
    next: usize,
    fail: usize,
}
impl Listed {
    /// The twelve inputs of vector i (vectors/README.md).
    fn vector(ids: [u8; 2], i: u32) -> Listed {
        let mut s = stream(0, &[&ids, b"pair", &i.to_le_bytes()]);
        Listed { inputs: (0..12).map(|_| s.take()).collect(), next: 0, fail: usize::MAX }
    }
}
impl Entropy for Listed {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        if self.next >= self.fail.min(self.inputs.len()) {
            return Err(Error::Entropy);
        }
        *out = self.inputs[self.next];
        self.next += 1;
        Ok(())
    }
}
fn hedge<R: KemSet>() -> Hedge<R> {
    Hedge::new(&mut from_fn(|i| i as u8), O.memory).unwrap()
}
fn split<R: KemSet>(ct: &[u8]) -> (&[u8], &[u8]) {
    ct.split_at(R::CIPHERTEXT_BYTES - R::PLAN.ct())
}
fn load<R: KemSet>(ids: [u8; 2], stored: &mut [u8], o: Options) -> Result<(SecretKey<R>, PublicKey<R>), Error> {
    SecretKey::restore(ids, stored, o)
}
/// The key pair of vector i, its first ciphertext and the key of that, and the source with four inputs left.
fn vector<R: KemSet>(i: u32, o: Options) -> (SecretKey<R>, PublicKey<R>, Vec<u8>, SharedKey, Listed) {
    let mut rng = Listed::vector(R::IDS, i);
    let (sk, pk) = SecretKey::generate(&hedge(), &mut rng, o).unwrap();
    let (ct, key) = pk.encapsulate(&hedge(), &mut rng, o).unwrap();
    (sk, pk, ct, key, rng)
}
