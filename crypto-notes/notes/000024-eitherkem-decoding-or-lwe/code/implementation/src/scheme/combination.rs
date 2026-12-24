//! The hashes of the combination: the split of the hedging key, the randomness of the LWE component, the check value and the shared key.
//! A `Stream` lives on the stack, so every function here that takes in a secret is called inside `scrubbed`.
use super::keccak::{sha3_384, x};
use super::{How, KEY, MESSAGE, SALT};
use crate::sys::{wipe, Buf};
use crate::{Entropy, Error, DRAW_BYTES};

/// Bytes of sigma2, the seed of the LWE component.
pub(crate) const SEED2: usize = 48;
/// Bytes of the check value that ties the stored keys of the two components to each other and to the set.
pub(crate) const CHECK: usize = 32;
/// Bytes of `work` below: two entropy inputs.
pub(crate) const WORK: usize = 2 * DRAW_BYTES;

/// One hedging key for each component: h1 | h2 = 96 bytes of X(33, ids | hedge).
#[inline(never)]
pub(crate) fn split(h: How, hedge: &[u8], h1: &mut [u8; 48], h2: &mut [u8]) {
    assert!(hedge.len() == 48 && h2.len() == 48);
    let mut stream = x(h.cpu, 33, &[&[h.p.id, h.p.pid], hedge]);
    stream.read(h1);
    stream.read(h2);
}
/// out = X(d, head | coin(d, info) | coin(d, info)). Takes two entropy inputs, into `work`, which is secret memory of the caller's and is
/// wiped here, also on an error.
#[inline(never)]
fn hedged(
    h: How,
    d: u8,
    head: &[&[u8]; 2],
    info: &[u8],
    h2: &[u8],
    rng: &mut dyn Entropy,
    work: &mut [u8],
    out: &mut [u8],
) -> Result<(), Error> {
    let coins: &mut [[u8; DRAW_BYTES]; 2] = work.as_chunks_mut().0.try_into().unwrap();
    // Both draws come first, so that the caller's source does not run while h2 is in registers or on the stack.
    let drawn = coins.iter_mut().try_for_each(|coin| rng.draw(coin));
    if drawn.is_ok() {
        for coin in coins.iter_mut() {
            let (_, hashed) = coin.split_at_mut(40);
            let mut stream = x(h.cpu, 55, &[&[h.p.id, h.p.pid, d], info, h2, hashed]);
            stream.read(hashed);
        }
        x(h.cpu, d, &[head[0], head[1], coins.as_flattened()]).read(out);
    }
    wipe(work);
    drawn
}
/// sigma2 = 48 bytes of X(57, ids | coin(57, ids) | coin(57, ids)).
#[inline(never)]
pub(crate) fn seed(h: How, h2: &[u8], rng: &mut dyn Entropy, work: &mut [u8], sigma2: &mut [u8]) -> Result<(), Error> {
    assert!(sigma2.len() == SEED2);
    let ids = [h.p.id, h.p.pid];
    hedged(h, 57, &[&ids, &[]], &ids, h2, rng, work, sigma2)
}
/// The salt and the message of the LWE component, at the start of `fresh`: X(54, pid | pkh2 | coin(54, pkh2) | coin(54, pkh2)).
#[inline(never)]
pub(crate) fn fresh(h: How, pkh2: &[u8; 64], h2: &[u8], rng: &mut dyn Entropy, work: &mut [u8], fresh: &mut [u8]) -> Result<(), Error> {
    assert!(fresh.len() == SALT + MESSAGE);
    hedged(h, 54, &[&[h.p.pid], pkh2], pkh2, h2, rng, work, fresh)
}
/// The check value of a stored key: 32 bytes of X(56, ids | pkh1 | name). Public.
pub(crate) fn check(h: How, pkh1: &[u8; 64], name: &[u8; 64]) -> [u8; CHECK] {
    x(h.cpu, 56, &[&[h.p.id, h.p.pid], pkh1, name]).take()
}
/// The shared key X(27, ids | K1 | K2 | aux).
#[inline(never)]
pub(crate) fn combine(h: How, name: &[u8], k1: &[u8], k2: &[u8; KEY], ct: &[u8]) -> Result<Buf<u8>, Error> {
    let (ids, kb, (ct1, ct2)) = ([h.p.id, h.p.pid], h.p.kb, ct.split_at(ct.len() - h.p.ct()));
    assert!(k1.len() == kb);
    let (aux, mut key) = (sha3_384(h.cpu, 29, &[&ids, name, ct2]), h.kept(kb)?);
    x(h.cpu, 27, &[&ids, k1, &k2[..kb], &ct1[..48 - kb], &aux[..80 - kb]]).read(&mut key);
    Ok(key)
}
