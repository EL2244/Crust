//! Keys (SPEC.md §3).
//!
//! The public key is a chain of seven layers. Layer i ≤ 6 is an LWE encryption of the secret sᵢ
//! under sᵢ₋₁, and layer 7 encrypts zero under k = s₆:
//!
//! ```text
//! tᵢ = Mᵢ + eᵢ − Aᵢ·sᵢ₋₁  mod qᵢ
//! ```

use vrf_primitives::secret::erase;

use crate::cache;
use crate::error::Error;
use crate::hash::{self, KeyHash, xof};
use crate::pack::{pack, unpack};
use crate::params::{
    FAN_LAYERS, FIRST_SECRET_WEIGHT, HEAD_BYTES, PUBLIC_KEY_BYTES, RANKS, SCALE_BITS, SHAPES, STRETCH_LAYERS,
};
use crate::prove::State;
use crate::ring::{self, DEGREE, Matrix, Poly, Residues};
use crate::sample;

// Here `index` is the number of a layer less one.

/// The entries of Aᵢ for i ≤ 6, which serve all keys.
pub(crate) fn shared_entries(index: usize) -> Vec<Residues> {
    let mut stream = xof(hash::SHARED_MATRIX, &[index as u8 + 1]);
    sample::uniform(&mut stream, SHAPES[index])
}

/// A₁, …, A₆.
pub(crate) fn expand_shared() -> Vec<Matrix> {
    let mut matrices = Vec::new();
    for index in 0..6 {
        matrices.push(Matrix::new(&shared_entries(index), SHAPES[index].columns));
    }
    matrices
}

/// A₇, given the encodings of the layers before it.
///
/// It has to be hashed from the rest of the key, because an owner who could choose it could prove
/// two outputs (proofs.md, Lemma 2).
fn binding_matrix(head: &[u8]) -> Matrix {
    let mut stream = xof(hash::BINDING_MATRIX, head);
    Matrix::new(&sample::uniform(&mut stream, SHAPES[6]), SHAPES[6].columns)
}

/// A public key, parsed and ready to verify proofs.
///
/// Parsing takes milliseconds and the result holds about 1.4 MB, so a verifier should keep the keys
/// that it uses often. The first key in a process also expands 3.8 MB of shared matrices.
#[derive(Clone)]
pub struct PublicKey {
    bytes: Vec<u8>,
    /// t₁, …, t₇.
    t: Vec<Matrix>,
    /// A₇.
    binding: Matrix,
    pub(crate) hash: KeyHash,
}

/// Reads tᵢ from the bytes that begin at `offset`, and says whether it is reduced.
fn read_layer(bytes: &[u8], offset: usize, index: usize) -> (Vec<Residues>, bool) {
    let shape = SHAPES[index];
    let mut t = vec![[0; DEGREE]; shape.rows];
    let mut reduced = true;
    for k in 0..shape.rows * DEGREE {
        let x = unpack(bytes, 8 * offset + k * shape.bits, shape.bits);
        reduced &= x < shape.modulus;
        t[k / DEGREE][k % DEGREE] = x;
    }
    (t, reduced)
}

/// Appends the encoding of tᵢ, and returns it ready for products.
fn append_layer(bytes: &mut Vec<u8>, index: usize, t: &[Residues]) -> Matrix {
    for row in 0..t.len() {
        pack(bytes, &t[row], SHAPES[index].bits);
    }
    Matrix::new(t, 1)
}

impl PublicKey {
    /// The length of an encoded key, which is 323,328 bytes.
    pub const BYTES: usize = PUBLIC_KEY_BYTES;

    /// Parses a key. This is step 1 of Verify (SPEC.md §6).
    ///
    /// No other validation is needed. Every string that parses fixes a single function, whether or
    /// not it came from key generation (proofs.md, Theorem 1).
    ///
    /// # Errors
    ///
    /// [`Error::KeyLength`] or [`Error::KeyRange`], if the bytes are not a canonical encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != PUBLIC_KEY_BYTES {
            return Err(Error::KeyLength);
        }
        let mut t = Vec::new();
        let mut offset = 0;
        for index in 0..7 {
            let (layer, reduced) = read_layer(bytes, offset, index);
            if !reduced {
                return Err(Error::KeyRange);
            }
            t.push(Matrix::new(&layer, 1));
            offset += SHAPES[index].rows * (DEGREE / 8) * SHAPES[index].bits;
        }
        let binding = binding_matrix(&bytes[..HEAD_BYTES]);
        Ok(Self { bytes: bytes.to_vec(), t, binding, hash: KeyHash::new(bytes) })
    }

    /// The key's encoding.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    fn from_secrets(secrets: &Secrets) -> Self {
        let mut bytes = Vec::with_capacity(PUBLIC_KEY_BYTES);
        let mut t = Vec::new();
        for index in 0..6 {
            t.push(append_layer(&mut bytes, index, &secrets.encrypt_shared(index)));
        }
        let binding = binding_matrix(&bytes);
        t.push(append_layer(&mut bytes, 6, &secrets.encrypt(6, &binding)));
        let hash = KeyHash::new(&bytes);
        Self { bytes, t, binding, hash }
    }

    /// The phase c·tᵢ + Aᵢ·z of layer i, modulo the prime q whatever the layer's own modulus.
    ///
    /// If z = y + c·sᵢ₋₁, this is Aᵢ·y + c·Mᵢ plus noise. So rounding it turns a response for one
    /// secret into a response for the next.
    pub(crate) fn phase(&self, index: usize, c: Poly, z: &[Poly]) -> Vec<Residues> {
        if index < 6 {
            self.t[index].sum_of_products(&[c], cache::shared(&index), z)
        } else {
            self.t[index].sum_of_products(&[c], &self.binding, z)
        }
    }
}

/// The bytes determine the rest.
impl PartialEq for PublicKey {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }

    // The translation to Lean cannot take the default method for this type.
    #[allow(clippy::partialeq_ne_impl)]
    fn ne(&self, other: &Self) -> bool {
        !self.eq(other)
    }
}

/// Everything that key generation draws from the seed.
pub(crate) struct Secrets {
    /// s₀, …, s₆.
    pub s: Vec<Vec<Poly>>,
    /// e₁, …, e₇.
    pub e: Vec<Vec<Poly>>,
}

/// The number of elements in s₁, …, s₆ and e₁, …, e₇.
const TERNARY_ELEMENTS: usize = 324;

impl Secrets {
    pub fn new(seed: &[u8; 32]) -> Self {
        let mut stream = xof(hash::SECRETS, seed);
        let mut s = Vec::new();
        s.push(sample::fixed_weight(&mut stream, RANKS[0], FIRST_SECRET_WEIGHT));
        let used = RANKS[0] * DEGREE * sample::PLACE_BYTES;
        let ternary = sample::ternary(&mut stream, TERNARY_ELEMENTS, used);
        let mut taken = 0;
        for i in 1..7 {
            s.push(ternary[taken..taken + RANKS[i]].to_vec());
            taken += RANKS[i];
        }
        let mut e = Vec::new();
        for index in 0..7 {
            e.push(ternary[taken..taken + SHAPES[index].rows].to_vec());
            taken += SHAPES[index].rows;
        }
        Self { s, e }
    }

    /// One row of Mᵢ.
    fn message(&self, index: usize, row: usize) -> Poly {
        let mut message = [0; DEGREE];
        if index < 6 {
            let rank = RANKS[index + 1];
            let (block, f) = (row / rank, &self.s[index + 1][row % rank]);
            let shift = if index < 2 {
                // The blocks (qᵢ/Bᵈ)·sᵢ, for d = 1, …, ℓ.
                message = *f;
                let layer = STRETCH_LAYERS[index];
                layer.modulus_bits - (block as u32 + 1) * layer.base_bits
            } else {
                // The blocks Δ·Pₐ(sᵢ), for a = 0, …, r − 1.
                FAN_LAYERS[index - 2].copy_part(f, block, &mut message, 0);
                SCALE_BITS
            };
            let scale = 1 << shift;
            for n in 0..DEGREE {
                message[n] *= scale;
            }
        }
        message
    }

    /// tᵢ.
    fn encrypt(&self, index: usize, a: &Matrix) -> Vec<Residues> {
        let mut t = a.product(&self.s[index]);
        for row in 0..SHAPES[index].rows {
            let message = self.message(index, row);
            for n in 0..DEGREE {
                let unreduced = (message[n] + self.e[index][row][n]) as i64 - ring::centre(t[row][n]);
                t[row][n] =
                    if index < 2 { unreduced & (SHAPES[index].modulus - 1) } else { ring::raise(unreduced) };
            }
        }
        t
    }

    /// tᵢ for i ≤ 6.
    fn encrypt_shared(&self, index: usize) -> Vec<Residues> {
        self.encrypt(index, cache::shared(&index))
    }
}

/// A secret key, expanded from its seed.
///
/// It holds its own public key, because Evaluate and Prove both hash it (SPEC.md §4 and §7), and
/// the specification requires it to be the seed's own.
/// It is erased when it is dropped.
#[derive(Clone)]
pub struct SecretKey {
    pub(crate) seed: [u8; 32],
    /// The key of the function.
    pub(crate) k: Vec<Poly>,
    /// V, the move that the walk adds or subtracts.
    pub(crate) movement: State,
    public: PublicKey,
}

impl SecretKey {
    /// Generates a key pair. This is KeyGen (SPEC.md §3).
    ///
    /// The seed must be 32 uniformly random bytes, and is all that needs to be stored.
    #[inline(never)]
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        vrf_primitives::set_flags!();
        let secrets = Secrets::new(seed);
        let public = PublicKey::from_secrets(&secrets);
        let movement = State::movement(&secrets);
        Self { seed: *seed, k: secrets.s[6].to_vec(), movement, public }
    }

    /// The matching public key.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    fn erase(&mut self) {
        erase(&mut self.seed);
        erase(self.k.as_flattened_mut());
        erase(self.movement.response.z.as_flattened_mut());
        erase(self.movement.masks.0[0].as_flattened_mut());
        erase(self.movement.masks.0[1].as_flattened_mut());
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.erase();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_key_is_erased() {
        let mut key = SecretKey::from_seed(&[7; 32]);
        let zero = |key: &SecretKey| {
            let (response, [first, second]) = (&key.movement.response, &key.movement.masks.0);
            [&key.k, &response.z, first, second].map(|part| part.as_flattened().iter().all(|&x| x == 0))
        };
        assert_eq!(zero(&key), [false; 4]);
        key.erase();
        assert_eq!((key.seed, zero(&key)), ([0; 32], [true; 4]));
    }

    #[test]
    fn a_drop_erases() {
        assert!(crate::after_drop::zero(SecretKey::from_seed(&[7; 32]), |key| &key.seed));
    }
}
