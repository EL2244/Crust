//! The parameter sets and the keys. In each key, `first` belongs to ShannonKEM and `second` to the LWE component.
#![forbid(unsafe_code)]
use crate::scheme::combination::{self, CHECK, SEED2, WORK};
use crate::scheme::{differ, lwe, How, Plan, MESSAGE, SALT};
use crate::sys::{self, scrubbed, wipe, Buf, Keep};
use crate::{Entropy, Error, Memory, Options};
use core::{fmt, marker::PhantomData};
use shannonkem::{KemSet as _, ShannonKem1, ShannonKem3, ShannonKem5};

pub(crate) mod sealed {
    pub trait Sealed {
        type First: shannonkem::KemSet;
        const PLAN: &'static crate::scheme::Plan;
    }
}
/// A parameter set: [`EitherKem1`], [`EitherKem3`] or [`EitherKem5`].
pub trait KemSet: sealed::Sealed {
    /// The two bytes that name the set: ShannonKEM's id, then the pid of the LWE component. They must be authenticated with the public key.
    const IDS: [u8; 2] = [Self::PLAN.id, Self::PLAN.pid];
    /// Length of a shared key.
    const KEY_BYTES: usize = Self::PLAN.kb;
    /// Length of a public key.
    const PUBLIC_KEY_BYTES: usize = Self::First::PUBLIC_KEY_BYTES + Self::PLAN.pk();
    /// Length of a ciphertext.
    const CIPHERTEXT_BYTES: usize = Self::First::CIPHERTEXT_BYTES + Self::PLAN.ct();
}
/// Bytes of ShannonKEM's stored key.
const SK1: usize = 80;
/// Where the check value starts.
const TAIL: usize = SK1 + SEED2;
/// Length of a stored secret key: ShannonKEM's 80 bytes, the seed of the LWE component (48), and a check value (32).
pub const SECRET_KEY_BYTES: usize = TAIL + CHECK;

/// The parameters of the LWE component. `set!` fills in the id.
const LWE1: Plan = Plan { id: 0, pid: 0xc1, kb: 32, n: 3072, la: 16, blocks: 47, counts: [1916, 2856, 1162, 210] };
const LWE3: Plan = Plan { id: 0, pid: 0xc3, kb: 32, n: 4096, la: 20, blocks: 62, counts: [3069, 4078, 1045, 0] };
const LWE5: Plan = Plan { id: 0, pid: 0xc5, kb: 48, n: 5120, la: 25, blocks: 77, counts: [3836, 5100, 1304, 0] };

macro_rules! set {
    ($doc:literal $name:ident: $first:ident, $second:ident) => {
        #[doc = $doc]
        #[derive(Debug)]
        pub enum $name {}
        impl sealed::Sealed for $name {
            type First = $first;
            const PLAN: &'static Plan = &Plan { id: $first::ID, ..$second }.checked();
        }
        impl KemSet for $name {}
        const _: () = assert!($first::SECRET_KEY_BYTES == SK1 && $first::KEY_BYTES == $second.kb);
    };
}
set!("Level 1: a 749 kB public key and a 703 kB ciphertext." EitherKem1: ShannonKem1, LWE1);
set!("Level 3: a 1.65 MB public key and a 1.49 MB ciphertext." EitherKem3: ShannonKem3, LWE3);
set!("Level 5: a 3.08 MB public key, a 2.87 MB ciphertext and a shared key of 48 bytes." EitherKem5: ShannonKem5, LWE5);

/// The hedging key: a party's own long-term secret of 48 random bytes, mixed into all of its randomness. A hash that depends on the set
/// splits it into one key for each component. Wiped on drop.
pub struct Hedge<R: KemSet> {
    first: shannonkem::Hedge,
    pub(crate) second: Buf<u8>,
    set: PhantomData<R>,
}
/// A public key of the set `R`, with the hashes that a sender needs.
pub struct PublicKey<R: KemSet> {
    pub(crate) first: shannonkem::PublicKey<R::First>,
    pub(crate) second: lwe::Public,
}
/// A secret key of the set `R`, ready for use. Wiped on drop.
pub struct SecretKey<R: KemSet> {
    pub(crate) first: shannonkem::SecretKey<R::First>,
    pub(crate) second: lwe::Secret,
    stored: Buf<u8>,
}
/// The shared key. Wiped on drop. `==` compares in constant time.
pub struct SharedKey(Buf<u8>);

macro_rules! opaque { ($($name:ident $(<$r:ident>)?),*) => {$(
    impl$(<$r: KemSet>)? fmt::Debug for $name$(<$r>)? {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str(concat!(stringify!($name), "(..)"))
        }
    }
)*}; }
opaque!(Hedge<R>, PublicKey<R>, SecretKey<R>, SharedKey);

/// Working memory stays locked (and wiped) from one call to the next. This gives back what is not in use.
pub fn release_memory() {
    shannonkem::release_memory();
    sys::release()
}
/// A call of the interface. What this crate leaves on the stack and in registers is cleared at the end, and also after each step on
/// secrets that comes before ShannonKEM or the caller's source runs: starting a thread can copy stale stack bytes to the heap, and a
/// source can save registers. Each crate frees only its own idle pages when a lock fails, so here both are freed for the next call.
fn call<T>(f: impl FnOnce() -> Result<T, Error>) -> Result<T, Error> {
    let result = scrubbed(f);
    if let Err(Error::Memory) = result {
        release_memory()
    }
    result
}
/// Moves secret bytes to protected memory. They are wiped, also on an error.
#[inline(never)]
fn take(bytes: &mut [u8], len: usize, memory: Memory) -> Result<Buf<u8>, Error> {
    let mut kept = if bytes.len() == len { Buf::new(len, memory, Keep::AcrossFork) } else { Err(Error::Length) };
    if let Ok(kept) = &mut kept {
        kept.copy_from_slice(bytes);
    }
    wipe(bytes);
    kept
}
/// Whether all bytes are equal, as in a string that was wiped.
#[inline(never)]
fn flat(bytes: &[u8]) -> bool {
    differ(&bytes[1..], &bytes[..bytes.len() - 1]) == 0
}

impl<R: KemSet> Hedge<R> {
    /// Moves the bytes into protected memory and wipes `bytes`, also on an error. Refuses 48 equal bytes.
    pub fn new(bytes: &mut [u8; 48], memory: Memory) -> Result<Self, Error> {
        call(|| {
            let (whole, h) = (take(bytes, 48, memory)?, How::new(R::PLAN, Options { memory, ..Options::default() })?);
            if flat(&whole) {
                return Err(Error::Hedge);
            }
            let (mut second, mut h1) = (h.kept::<u8>(48)?, [0; 48]);
            scrubbed(|| combination::split(h, &whole, &mut h1, &mut second));
            Ok(Hedge { first: shannonkem::Hedge::new(&mut h1, memory)?, second, set: PhantomData })
        })
    }
}
impl SharedKey {
    /// The `KEY_BYTES` bytes of the key.
    pub fn expose(&self) -> &[u8] {
        &self.0
    }
    /// Whether the key equals `other`. The time depends on the lengths only.
    pub fn equals(&self, other: &[u8]) -> bool {
        self.0.len() == other.len() && scrubbed(|| differ(&self.0, other) == 0)
    }
}
impl PartialEq for SharedKey {
    fn eq(&self, other: &SharedKey) -> bool {
        self.equals(&other.0)
    }
}
impl Eq for SharedKey {}

impl<R: KemSet> PublicKey<R> {
    /// `ids` are the two bytes that were authenticated with the key, which does not contain them.
    /// Refuses those of another set, a wrong length, and a key that fails the check of either component.
    pub fn from_bytes(ids: [u8; 2], bytes: &[u8]) -> Result<Self, Error> {
        if ids != R::IDS {
            return Err(Error::Malformed);
        }
        if bytes.len() != R::PUBLIC_KEY_BYTES {
            return Err(Error::Length);
        }
        let (pk1, pk2) = bytes.split_at(R::First::PUBLIC_KEY_BYTES);
        let second = lwe::Public::new(How::new(R::PLAN, Options::default())?, pk2.to_vec())?;
        Ok(PublicKey { first: shannonkem::PublicKey::from_bytes(pk1.to_vec())?, second })
    }
    /// The two bytes that name the set of this key.
    pub fn ids(&self) -> [u8; 2] {
        R::IDS
    }
    /// The bytes to publish.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.first.as_bytes(), &self.second.bytes].concat()
    }
    /// A ciphertext and the key that it carries. Takes four entropy inputs.
    pub fn encapsulate(&self, hedge: &Hedge<R>, rng: &mut dyn Entropy, o: Options) -> Result<(Vec<u8>, SharedKey), Error> {
        call(|| {
            let h = How::new(R::PLAN, o)?;
            let (mut work, mut fresh) = (h.scratch::<u8>(WORK)?, h.scratch::<u8>(SALT + MESSAGE)?);
            let (mut ct, k1) = self.first.encapsulate(&hedge.first, rng, o)?;
            scrubbed(|| combination::fresh(h, &self.second.hash, &hedge.second, rng, &mut work, &mut fresh))?;
            ct.reserve_exact(h.p.ct());
            ct.resize(R::CIPHERTEXT_BYTES, 0);
            let k2 = self.second.seal(h, fresh[..].try_into().unwrap(), &mut ct[R::First::CIPHERTEXT_BYTES..])?;
            let key = combination::combine(h, &self.second.name, k1.expose(), &k2, &ct)?;
            Ok((ct, SharedKey(key)))
        })
    }
}

impl<R: KemSet> SecretKey<R> {
    /// A new key pair. Takes four entropy inputs. Each component ends with a consistency test.
    pub fn generate(hedge: &Hedge<R>, rng: &mut dyn Entropy, o: Options) -> Result<(Self, PublicKey<R>), Error> {
        call(|| {
            let h = How::new(R::PLAN, o)?;
            let (mut work, mut stored) = (h.scratch::<u8>(WORK)?, h.kept::<u8>(SECRET_KEY_BYTES)?);
            let (first, pk1) = shannonkem::SecretKey::generate(&hedge.first, rng, o)?;
            scrubbed(|| combination::seed(h, &hedge.second, rng, &mut work, &mut stored[SK1..TAIL]))?;
            // Only now, so that the caller's source never runs while bytes of sk1 are in registers.
            scrubbed(|| stored[..SK1].copy_from_slice(first.expose()));
            let (mut sk, pk) = Self::finish(h, first, pk1, stored)?;
            let check = Self::check(h, &pk);
            sk.stored[TAIL..].copy_from_slice(&check);
            sk.second.consistency_test(h, &pk.second)?;
            Ok((sk, pk))
        })
    }
    /// Loads what `expose` gave, and wipes it, also on an error (keep another copy). `ids` are the two bytes that were kept with the key,
    /// which does not contain them. It computes the public key again, which is slow. It refuses another set, a wrong length, and a key
    /// whose check values do not fit, as happens if it is damaged or put together from parts of two keys.
    pub fn restore(ids: [u8; 2], stored: &mut [u8], o: Options) -> Result<(Self, PublicKey<R>), Error> {
        call(|| {
            let stored = take(stored, SECRET_KEY_BYTES, o.memory)?;
            if ids != R::IDS || flat(&stored[SK1..TAIL]) {
                return Err(Error::Malformed);
            }
            let h = How::new(R::PLAN, o)?;
            let mut sk1 = h.scratch::<u8>(SK1)?;
            scrubbed(|| sk1.copy_from_slice(&stored[..SK1]));
            let (first, pk1) = shannonkem::SecretKey::restore_pair(&mut sk1, o)?;
            let (sk, pk) = Self::finish(h, first, pk1, stored)?;
            if differ(&Self::check(h, &pk), &sk.stored[TAIL..]) != 0 {
                return Err(Error::Malformed);
            }
            Ok((sk, pk))
        })
    }
    /// Adds the key pair of the LWE component, from its 48 stored bytes.
    fn finish(
        h: How,
        first: shannonkem::SecretKey<R::First>,
        pk1: shannonkem::PublicKey<R::First>,
        stored: Buf<u8>,
    ) -> Result<(Self, PublicKey<R>), Error> {
        let (second, pk2) = scrubbed(|| lwe::Secret::new(h, stored[SK1..TAIL].try_into().unwrap()))?;
        Ok((SecretKey { first, second, stored }, PublicKey { first: pk1, second: pk2 }))
    }
    /// The check value that belongs to a public key. Public.
    fn check(h: How, pk: &PublicKey<R>) -> [u8; CHECK] {
        combination::check(h, pk.first.hash(), &pk.second.name)
    }
    /// The two bytes that name the set of this key.
    pub fn ids(&self) -> [u8; 2] {
        R::IDS
    }
    /// The `SECRET_KEY_BYTES` bytes to store. Keep `ids` with them.
    pub fn expose(&self) -> &[u8] {
        &self.stored
    }
    /// The key of a ciphertext. One that was not made honestly gives a key derived from secret strings of the owner, and no error. The only
    /// errors are a wrong length, a lack of secret memory, a failed self-test and damage to the loaded key (load it again).
    pub fn decapsulate(&self, ct: &[u8], o: Options) -> Result<SharedKey, Error> {
        call(|| {
            if ct.len() != R::CIPHERTEXT_BYTES {
                return Err(Error::Length);
            }
            let h = How::new(R::PLAN, o)?;
            // The caller's bytes are read once, since they may lie in memory that someone else can change.
            let ct = core::hint::black_box(ct.to_vec());
            let (ct1, ct2) = ct.split_at(R::First::CIPHERTEXT_BYTES);
            // ShannonKEM runs first, so that no secret of this crate is on the stack while it starts threads.
            // Whether one component accepts has no effect on the other.
            let k1 = self.first.decapsulate(ct1, o)?;
            let (k2, _) = self.second.open(h, ct2)?;
            combination::combine(h, self.second.name(), k1.expose(), &k2, &ct).map(SharedKey)
        })
    }
}
