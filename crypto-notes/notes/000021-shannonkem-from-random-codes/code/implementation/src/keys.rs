//! The parameter sets and the keys.
//!
//! The owner publishes a [`PublicKey`] once. A sender calls [`PublicKey::encapsulate`] and sends the ciphertext; the owner
//! calls [`SecretKey::decapsulate`]. A ciphertext that was not made honestly gives a key derived from a secret string of the owner.
#![forbid(unsafe_code)]
use crate::scheme::code::{Level, SLOT};
use crate::scheme::keccak::xof;
use crate::scheme::kem::{mark, Dec, Enc, Gen, How, Plan, KEPT, PKH, SALT, SEED, SHORT};
use crate::scheme::matrix::tested;
use crate::scheme::tree::Tree;
use crate::sys::{self, crew, scrubbed, Buf, Keep};
use crate::{Entropy, Error, Hedge, Options, DRAW_BYTES};
use core::{fmt, marker::PhantomData};

pub(crate) mod sealed {
    pub trait Sealed {
        const PLAN: super::Plan;
    }
}
/// A parameter set: [`ShannonKem1`], [`ShannonKem3`] or [`ShannonKem5`].
pub trait KemSet: sealed::Sealed {
    /// The byte that names the set. It must be authenticated with the public key.
    const ID: u8 = Self::PLAN.id;
    /// Length of a shared key.
    const KEY_BYTES: usize = Self::PLAN.key;
    /// Length of a public key.
    const PUBLIC_KEY_BYTES: usize = Self::PLAN.pk;
    /// Length of a ciphertext.
    const CIPHERTEXT_BYTES: usize = Self::PLAN.ct;
    /// Length of the secret from which a key pair is made.
    const SECRET_BYTES: usize = SHORT;
    /// Length of a stored secret key: the secret, then the first 32 bytes of the hash of the public key.
    const SECRET_KEY_BYTES: usize = SHORT + CHECK;
}
/// Length of the hash of a public key.
pub const HASH_BYTES: usize = PKH;
const CHECK: usize = 32;
macro_rules! set {
    ($(#[$d:meta])* $n:ident = $p:expr) => {
        $(#[$d])*
        #[derive(Debug)]
        pub enum $n {}
        impl $crate::keys::sealed::Sealed for $n {
            const PLAN: Plan = $p;
        }
        impl KemSet for $n {}
    };
}
#[cfg(test)]
pub(crate) use set;
// The arguments are: id, k, the weights [ta, tb], the numbers of vectors [la, lb], [message bits, links in the chain, m0],
// inner blocks, the bounds [B1, B2, B3] of the overlap test, bytes of the shared key, the clipping bound, and the two
// levels of the message code. A new set also needs a line in `gather::grid`.
set!(/** Level 1: a 669 kB public key and a 623 kB ciphertext. */ ShannonKem1 = Plan::new(0xb7, 63744, [248, 248], [84, 78], [144, 4096, 192], 13, [151230, 154, 39], 32, 203,
    Level::new([8, 2, 188, 2, 5], &[&[15, 15, 12], &[15]]),
    Level::new([16, 8, 199, 2, 7], &[&[21, 18, 18, 15, 15, 12, 9, 9, 6, 6, 6, 3, 3], &[18, 15, 15, 11, 11, 8, 7, 4, 4], &[14, 10, 10, 5, 5], &[10, 6, 6]])));
set!(/** Level 3: a 1.52 MB public key and a 1.38 MB ciphertext. */ ShannonKem3 = Plan::new(0xb4, 108288, [332, 332], [112, 102], [208, 4096, 256], 17, [258866, 211, 49], 32, 279,
    Level::new([8, 4, 261, 2, 5], &[&[15, 12, 12, 12, 9, 9, 9], &[14, 12, 12, 8, 8], &[10, 9, 8], &[6]]),
    Level::new([16, 11, 274, 2, 7], &[&[21, 18, 18, 15, 15, 15, 12, 12, 12, 9, 9, 6, 6, 6, 6, 3, 3, 3, 3, 3, 3], &[20, 17, 16, 14, 12, 11, 10, 8, 7, 7, 4, 4, 4], &[16, 13, 12, 9, 8, 5, 5, 5], &[12, 9, 6, 6, 6], &[7]])));
set!(/** Level 5: a 2.87 MB public key, a 2.74 MB ciphertext and a shared key of 48 bytes. */ ShannonKem5 = Plan::new(0xb6, 182272, [428, 428], [126, 120], [264, 8192, 320], 20, [424724, 252, 59], 48, 318,
    Level::new([8, 7, 296, 2, 5], &[&[15, 15, 15, 12, 12, 9, 9, 6, 6, 3, 3, 3, 3], &[16, 12, 12, 8, 8, 7, 4], &[12, 10, 9, 5, 5], &[6]]),
    Level::new([16, 13, 313, 2, 6], &[&[18, 15, 15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 3, 3, 3, 3], &[15, 12, 11, 8, 7, 7, 4, 4, 4, 4, 4, 4], &[11, 8, 5, 5, 5, 5], &[6, 6, 6]])));

pub(crate) fn how(p: &Plan, o: Options) -> How<'_> {
    How { p, mem: o.memory, threads: o.hands() }
}
/// One hedged coin in each 88 bytes of `out`. All draws come first, so that the source never runs on a stack that still holds the hedge.
fn coins(out: &mut [u8], rng: &mut dyn Entropy, id: &[u8], d: u8, tie: &[u8], hedge: &Hedge) -> Result<(), Error> {
    out.as_chunks_mut().0.iter_mut().try_for_each(|c| rng.draw(c))?;
    for c in out.as_chunks_mut::<DRAW_BYTES>().0 {
        let mut mix = [0; 48];
        xof(&mut mix, 10, &[id, &[d], tie, &hedge.0, &c[40..]]);
        c[40..].copy_from_slice(&mix);
        sys::wipe(&mut mix);
    }
    Ok(())
}
// Not generic and not inlined, so that the scheme is compiled once, as part of this crate.
#[inline(never)]
fn make(o: Options, job: Gen) -> Result<(u64, Buf<u64>), Error> {
    crew(job.h.threads, || tested(o.backend, job))
}
#[inline(never)]
fn enc(o: Options, job: Enc) -> Result<(), Error> {
    crew(job.h.threads, || tested(o.backend, job))
}
#[inline(never)]
fn dec(o: Options, job: Dec) -> Result<(), Error> {
    crew(job.h.threads, || tested(o.backend, job))
}
#[inline(never)]
fn hash(o: Options, job: Tree) {
    sys::dispatch(o.backend, job)
}

/// A public key with its hash.
pub struct PublicKey<R: KemSet> {
    bytes: Vec<u8>,
    pkh: Vec<u8>,
    set: PhantomData<R>,
}
/// A secret key. It does not hold the public key, which decapsulation does not use. Wiped on drop.
pub struct SecretKey<R: KemSet> {
    /// The expanded secret, the hash of the public key, and the stored key.
    pub(crate) kept: Buf<u8>,
    /// The secret vectors as bits, and the table of the slot rows, which gives the vectors away; sums of both, against damage.
    pub(crate) words: Buf<u64>,
    pub(crate) table: Buf<u64>,
    pub(crate) sums: Buf<u64>,
    /// The number of samples that the overlap test refused.
    #[allow(dead_code)]
    pub(crate) tries: u64,
    pub(crate) seed: Vec<u8>,
    set: PhantomData<R>,
}
/// The shared key. Wiped on drop.
pub struct SharedKey(Buf<u8>);
impl SharedKey {
    /// The `KEY_BYTES` bytes of the key.
    pub fn expose(&self) -> &[u8] {
        &self.0
    }
}
impl fmt::Debug for SharedKey {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("SharedKey(..)")
    }
}
impl<R: KemSet> fmt::Debug for PublicKey<R> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("PublicKey(..)")
    }
}
impl<R: KemSet> fmt::Debug for SecretKey<R> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("SecretKey(..)")
    }
}

impl<R: KemSet> PublicKey<R> {
    /// Refuses a wrong length, and a key that fails the weight check.
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, Error> {
        Self::checked(bytes, Options::default())
    }
    fn checked(bytes: Vec<u8>, o: Options) -> Result<Self, Error> {
        if bytes.len() != R::PUBLIC_KEY_BYTES {
            return Err(Error::Length);
        }
        let k = R::PLAN.a.k as u64;
        let off = |y: &[u8]| (2 * y.as_chunks().0.iter().map(|b| u64::from_le_bytes(*b).count_ones() as u64).sum::<u64>()).abs_diff(k);
        if bytes[SEED..].chunks(R::PLAN.a.k / 8).any(|y| off(y).pow(2) > 512 * k) {
            return Err(Error::Malformed);
        }
        let mut pkh = vec![0; PKH];
        hash(o, Tree(&mut pkh, 19, R::PLAN.id, &[], &bytes));
        Ok(PublicKey { bytes, pkh, set: PhantomData })
    }
    /// The bytes to publish.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// The hash of the key, which the paper calls pkh.
    pub fn hash(&self) -> &[u8; HASH_BYTES] {
        self.pkh[..].try_into().unwrap()
    }
    /// A ciphertext and the key that it carries. Takes two entropy samples.
    pub fn encapsulate(&self, hedge: &Hedge, rng: &mut dyn Entropy, o: Options) -> Result<(Vec<u8>, SharedKey), Error> {
        scrubbed(|| {
            let mut b = Buf::new(2 * DRAW_BYTES + SALT + R::PLAN.mb, o.memory, Keep::ZeroInChild)?;
            let (coin, fresh) = b.split_at_mut(2 * DRAW_BYTES);
            coins(coin, rng, R::PLAN.id(), 22, &self.pkh, hedge)?;
            xof(fresh, 22, &[R::PLAN.id(), &self.pkh, coin]);
            self.seal(fresh, o)
        })
    }
    pub(crate) fn seal(&self, fresh: &[u8], o: Options) -> Result<(Vec<u8>, SharedKey), Error> {
        let (mut ct, mut key) = (vec![0; R::CIPHERTEXT_BYTES], Buf::new(R::KEY_BYTES, o.memory, Keep::AcrossFork)?);
        enc(o, Enc { h: how(&R::PLAN, o), pk: &self.bytes, pkh: &self.pkh, fresh, ct: &mut ct, key: &mut key })?;
        Ok((ct, SharedKey(key)))
    }
}

impl<R: KemSet> SecretKey<R> {
    /// A new key pair. Takes two entropy samples.
    pub fn generate(hedge: &Hedge, rng: &mut dyn Entropy, o: Options) -> Result<(Self, PublicKey<R>), Error> {
        scrubbed(|| {
            let mut b = Buf::new(2 * DRAW_BYTES + R::SECRET_BYTES, o.memory, Keep::ZeroInChild)?;
            let (coin, secret) = b.split_at_mut(2 * DRAW_BYTES);
            coins(coin, rng, R::PLAN.id(), 25, R::PLAN.id(), hedge)?;
            xof(secret, 25, &[R::PLAN.id(), coin]);
            Self::from_secret(secret, o)
        })
    }
    pub(crate) fn expand(secret: &mut [u8], pk: &mut [u8], o: Options) -> Result<Self, Error> {
        scrubbed(|| {
            let differ = secret.iter().fold(sys::opaque_zero() as u8, |d, x| d | x ^ secret[0]);
            let kept = Buf::new(KEPT + PKH + SHORT + CHECK, o.memory, Keep::AcrossFork).map(|mut b| {
                b[KEPT + PKH..].iter_mut().zip(&*secret).for_each(|(o, x)| *o = *x);
                b
            });
            sys::wipe(secret);
            if secret.len() != SHORT {
                return Err(Error::Length);
            }
            // catches a second use of a wiped secret
            if differ == 0 {
                return Err(Error::Malformed);
            }
            let (mut kept, p) = (kept?, &R::PLAN);
            // columns in fours
            let mut table = Buf::new(2 * p.b.l.next_multiple_of(4) << SLOT, o.memory, Keep::AcrossFork)?;
            let mut sums = Buf::new(1 + 2 * p.b.l.div_ceil(4), o.memory, Keep::AcrossFork)?;
            let (long, short) = kept.split_at_mut(KEPT + PKH);
            xof(&mut long[..KEPT], 21, &[R::PLAN.id(), &short[..SHORT]]);
            let (tries, words) = make(o, Gen { h: how(p, o), kept: &kept, table: &mut table, sums: &mut sums, pk })?;
            Ok(SecretKey { kept, words, table, sums, tries, seed: pk[..SEED].to_vec(), set: PhantomData })
        })
    }
    pub(crate) fn pair(secret: &mut [u8], o: Options) -> Result<(Self, PublicKey<R>), Error> {
        let mut pk = vec![0; R::PUBLIC_KEY_BYTES];
        let mut sk = Self::expand(secret, &mut pk, o)?;
        let pk = PublicKey::checked(pk, o)?;
        sk.kept[KEPT..KEPT + PKH].copy_from_slice(&pk.pkh);
        sk.kept[KEPT + PKH + SHORT..].copy_from_slice(&pk.pkh[..CHECK]);
        sk.sums[0] ^= mark(&sk.kept[..KEPT + PKH], &sk.seed);
        Ok((sk, pk))
    }
    /// The key pair of a secret of `R::SECRET_BYTES` uniform bytes, which is wiped, also on an error. It costs as much as
    /// `generate`. Both end with a trial encapsulation and decapsulation.
    pub fn from_secret(secret: &mut [u8], o: Options) -> Result<(Self, PublicKey<R>), Error> {
        let all = || {
            let (sk, pk) = Self::pair(secret, o)?;
            sk.trial(&pk, o)?;
            Ok((sk, pk))
        };
        scrubbed(|| crew(how(&R::PLAN, o).threads, all))
    }
    /// One ciphertext there and back, which catches gross faults only. The message is fixed and the outcome is public.
    pub(crate) fn trial(&self, pk: &PublicKey<R>, o: Options) -> Result<(), Error> {
        scrubbed(|| {
            let (ct, key) = pk.seal(&vec![0xb1; SALT + R::PLAN.mb], o)?;
            let back = self.open(&ct, o, None)?;
            let differ = key.expose().iter().zip(back.expose()).fold(sys::opaque_zero() as u8, |d, (a, b)| d | a ^ b);
            if differ == 0 {
                Ok(())
            } else {
                Err(Error::Malformed)
            }
        })
    }
    /// Loads what `expose` gave, and wipes it, also on an error (keep another copy). It computes the public key and the table again, which is
    /// slow, and refuses a key whose last 32 bytes do not fit.
    pub fn restore(stored: &mut [u8], o: Options) -> Result<Self, Error> {
        scrubbed(|| Ok(Self::restore_pair(stored, o)?.0))
    }
    /// As [`Self::restore`], and gives the public key too, at no extra cost.
    pub fn restore_pair(stored: &mut [u8], o: Options) -> Result<(Self, PublicKey<R>), Error> {
        let (secret, check) = stored.split_at_mut(stored.len().saturating_sub(CHECK));
        let pair = scrubbed(|| Self::pair(secret, o).and_then(|x| if x.1.pkh[..CHECK] == *check { Ok(x) } else { Err(Error::Malformed) }));
        sys::wipe(check);
        pair
    }
    /// The `R::SECRET_KEY_BYTES` bytes to store.
    pub fn expose(&self) -> &[u8] {
        &self.kept[KEPT + PKH..]
    }
    /// The key of a ciphertext. The only errors are a wrong length, a lack of memory, a failed self-test and damage to the loaded key (load the key again).
    pub fn decapsulate(&self, ct: &[u8], o: Options) -> Result<SharedKey, Error> {
        scrubbed(|| self.open(ct, o, None))
    }
    /// As [`Self::decapsulate`], but with refusals shown: after running in full, it gives `Ok(None)` for a ciphertext that fails the re-encryption check.
    pub fn decapsulate_or_refuse(&self, ct: &[u8], o: Options) -> Result<Option<SharedKey>, Error> {
        let mut refuse = !0;
        scrubbed(|| self.open(ct, o, Some(&mut refuse))).map(|key| (refuse == 0).then_some(key))
    }
    fn open(&self, ct: &[u8], o: Options, shown: Option<&mut u8>) -> Result<SharedKey, Error> {
        if ct.len() != R::CIPHERTEXT_BYTES {
            return Err(Error::Length);
        }
        // One read of the caller's bytes, which may lie in memory that someone else can change; all steps use the copy.
        let ct = &mut core::hint::black_box(ct.to_vec());
        let mut key = Buf::new(R::KEY_BYTES, o.memory, Keep::AcrossFork)?;
        dec(
            o,
            Dec {
                h: how(&R::PLAN, o),
                seed: &self.seed,
                kept: &self.kept[..KEPT + PKH],
                words: &self.words,
                table: &self.table,
                sums: &self.sums,
                ct,
                key: &mut key,
                shown,
            },
        )?;
        Ok(SharedKey(key))
    }
}
