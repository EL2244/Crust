//! The keys and labels of the alternating Ascon VRF.

use std::fmt;

use crate::ascon::constraints::{MIDPOINT_BITS, check_call, check_lifting, lifted_key_bits};
use crate::bits::{self, load_number, take};
use crate::field::Gf320;
use crate::vole::Ring;
use crate::{CryptoRng, Error, KeySize, ascon, hash};

const SEED_BYTES: usize = 16;

/// Whether a generation labels with E or with its inverse. Generations alternate, so that a
/// rotation's circuit runs E only forwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parity {
    /// The label is `E_k(αu + β)`.
    Even,
    /// The label is `E_k^-1(αu + β)`.
    Odd,
}

/// The VRF's value at an input, which is the input's place in the directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Label(pub [u8; Label::BYTES]);

impl Label {
    /// The length of a label.
    pub const BYTES: usize = 40;

    pub(crate) fn element(&self) -> Gf320 {
        Gf320::from_bytes(&self.0)
    }
}

/// One generation's public key, `(seed, E_k(H(seed)))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    size: KeySize,
    pub(crate) seed: u128,
    pub(crate) image: Gf320,
    /// The map `u ↦ αu + β`, which is derived from the rest.
    pub(crate) mask: Affine,
}

impl PublicKey {
    /// The length of an encoded public key.
    pub const BYTES: usize = 56;

    fn new(size: KeySize, seed: u128, image: Gf320) -> Self {
        let alpha = Gf320(hash::alpha(seed, &image.0));
        let mask = Affine {
            factor: if alpha.is_zero() {
                Gf320([1, 0, 0, 0, 0])
            } else {
                alpha
            },
            offset: Gf320(hash::beta(seed, &image.0)),
        };
        Self {
            size,
            seed,
            image,
            mask,
        }
    }

    /// Decodes a public key. The encoding omits the key size, which a directory must fix.
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != Self::BYTES {
            return Err(Error::BadLength);
        }
        let image = Gf320::from_bytes(&take::<40>(bytes, SEED_BYTES));
        Ok(Self::new(size, load_number(bytes, 0), image))
    }

    /// Encodes the public key.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bytes[..SEED_BYTES].copy_from_slice(&self.seed.to_le_bytes());
        bytes[SEED_BYTES..].copy_from_slice(&self.image.to_bytes());
        bytes
    }

    /// The size of the secret key.
    pub fn key_size(&self) -> KeySize {
        self.size
    }

    /// The generation's parity, which is the first bit of the seed.
    pub fn parity(&self) -> Parity {
        if self.seed & 1 == 0 {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    /// The point `αu + β` of an input.
    pub(crate) fn point(&self, input: &[u8]) -> Gf320 {
        self.mask.apply(Gf320(hash::input(input)))
    }

    /// Takes the committed bits of [`SecretKey::put_witness`], and appends the values that vanish if
    /// its key opens this public key.
    pub(crate) fn check_opening<R: Ring>(&self, witness: &[R], out: &mut Vec<R>) {
        let len = lifted_key_bits(self.size);
        let (lifted, midpoint) = (&witness[..len], &witness[len..]);
        check_lifting(lifted, out);
        let input = seed_point(self.seed);
        check_call(self.size, lifted, input, self.image, midpoint, out);
    }

    /// A copy, for a statement to keep.
    pub(crate) fn copied(&self) -> Self {
        Self {
            size: self.size,
            seed: self.seed,
            image: self.image,
            mask: self.mask,
        }
    }
}

/// The point at which a public key evaluates E.
fn seed_point(seed: u128) -> Gf320 {
    Gf320(hash::seed_point(seed))
}

/// The length of what [`SecretKey::put_witness`] writes.
pub(crate) fn key_witness_bits(size: KeySize) -> usize {
    lifted_key_bits(size) + MIDPOINT_BITS
}

/// One generation's secret key, which is erased when it is dropped.
pub struct SecretKey {
    pub(crate) key: ascon::Key,
    public: PublicKey,
}

impl SecretKey {
    /// Draws a key.
    pub fn generate<G: CryptoRng>(
        size: KeySize,
        parity: Parity,
        rng: &mut G,
    ) -> Result<Self, Error> {
        let mut key = vec![0; size.bits() / 8];
        rng.fill(&mut key)?;
        let mut seed = vec![0; SEED_BYTES];
        rng.fill(&mut seed)?;
        let seed = load_number(&seed, 0) & !1;
        let seed = match parity {
            Parity::Even => seed,
            Parity::Odd => seed | 1,
        };
        Ok(Self::new(size, ascon::Key::from_bytes(size, &key)?, seed))
    }

    /// Draws an independent key for the next generation, which has the other parity.
    pub fn generate_next<G: CryptoRng>(&self, rng: &mut G) -> Result<Self, Error> {
        let parity = match self.public.parity() {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        };
        Self::generate(self.public.size, parity, rng)
    }

    fn new(size: KeySize, key: ascon::Key, seed: u128) -> Self {
        let public = PublicKey::new(size, seed, key.encrypt(seed_point(seed)));
        Self { key, public }
    }

    /// Decodes a secret key.
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        let len = size.bits() / 8;
        if bytes.len() != len + SEED_BYTES {
            return Err(Error::BadLength);
        }
        let key = ascon::Key::from_bytes(size, &bytes[..len])?;
        Ok(Self::new(size, key, load_number(bytes, len)))
    }

    /// Encodes the secret key, as k followed by the seed.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bits::write(&mut bytes, &self.key.words, self.public.size.bits() / 8);
        bytes.extend_from_slice(&self.public.seed.to_le_bytes());
        bytes
    }

    /// The matching public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Evaluates the VRF without a proof.
    pub fn label<T: AsRef<[u8]>>(&self, input: T) -> Label {
        self.label_of_point(self.public.point(input.as_ref()))
    }

    pub(crate) fn label_of_point(&self, point: Gf320) -> Label {
        let label = match self.public.parity() {
            Parity::Even => self.key.encrypt(point),
            Parity::Odd => self.key.decrypt(point),
        };
        Label(label.to_bytes())
    }

    pub(crate) fn point_of_label(&self, label: &Label) -> Gf320 {
        match self.public.parity() {
            Parity::Even => self.key.decrypt(label.element()),
            Parity::Odd => self.key.encrypt(label.element()),
        }
    }

    /// Adds the lifted key and the midpoint of the public key's call to a witness, from place
    /// `start` on.
    pub(crate) fn put_witness(&self, witness: &mut [u64], start: usize) {
        self.key.put_lifted(witness, start);
        let midpoint = start + lifted_key_bits(self.public.size);
        let input = seed_point(self.public.seed);
        self.key.put_midpoint(witness, midpoint, input);
    }
}

impl fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecretKey")
            .field("public", &self.public)
            .finish_non_exhaustive()
    }
}

/// An invertible map `x ↦ factor·x + offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Affine {
    pub factor: Gf320,
    pub offset: Gf320,
}

impl Affine {
    pub fn apply(&self, x: Gf320) -> Gf320 {
        self.factor.mul(x).add(self.offset)
    }

    /// The map that takes `from.apply(u)` to `to.apply(u)` for every u.
    pub fn between(from: &Self, to: &Self) -> Self {
        let factor = to.factor.mul(from.factor.invert());
        Self {
            factor,
            offset: factor.mul(from.offset).add(to.offset),
        }
    }
}
