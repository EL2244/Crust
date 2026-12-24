//! Direct proofs of labels, and the proof of knowledge that is published with each key.

use crate::ascon::constraints::{MIDPOINT_BITS, check_call, lifted_key_bits};
use crate::bits::{self, take};
use crate::field::Gf320;
use crate::hash::{self, Digest, Lanes};
use crate::keys::key_witness_bits;
use crate::vole::{self, First, Receiver, Relation, Ring, Shape};
use crate::{CryptoRng, Error, KeySize, Label, Parity, PublicKey, SecretKey, rng};

/// A proof of knowledge of a secret key. It takes 3,459 bytes, or 3,448 with a 128-bit key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyProof(vole::Proof);

impl KeyProof {
    /// Decodes a proof.
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self(vole::Proof::from_bytes(shape(size, 0), bytes)?))
    }

    /// Encodes the proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.to_bytes()
    }
}

/// Some labels, with one proof that a single key fits them all and the public key. Each label adds
/// 480 bytes to the size of a [`KeyProof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectProof {
    labels: Vec<Label>,
    proof: vole::Proof,
}

impl DirectProof {
    /// The most labels in one proof.
    pub const MAX_LABELS: usize = 65536;

    /// Decodes a proof, whose length gives the number of labels.
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        let base = shape(size, 0).proof_bytes();
        let per_label = Label::BYTES + shape(size, 1).proof_bytes() - base;
        let count = bytes.len().saturating_sub(base) / per_label;
        if count > Self::MAX_LABELS {
            return Err(Error::BadLength);
        }
        let proof = vole::Proof::from_bytes(shape(size, count), &bytes[count * Label::BYTES..])?;
        let mut labels = Vec::with_capacity(count);
        for i in 0..count {
            labels.push(Label(take::<40>(bytes, i * Label::BYTES)));
        }
        Ok(Self { labels, proof })
    }

    /// Encodes the labels and then the proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for i in 0..self.labels.len() {
            bytes.extend_from_slice(&self.labels[i].0);
        }
        bytes.extend_from_slice(&self.proof.to_bytes());
        bytes
    }
}

impl SecretKey {
    /// Proves knowledge of this key to the auditors.
    pub fn prove_knowledge<G: CryptoRng>(&self, rng: &mut G) -> Result<KeyProof, Error> {
        let key = self.public_key();
        let shape = shape(key.key_size(), 0);
        let coins = rng::numbers(rng, vole::coin_count(shape))?;
        let mut witness = bits::zeros(shape.witness_bits);
        self.put_witness(&mut witness, 0);
        Ok(KeyProof(vole::prove(&Knowledge { key }, &witness, &coins)?))
    }

    /// Evaluates the VRF at each input, and proves all the labels together.
    pub fn prove<T: AsRef<[u8]>, G: CryptoRng>(
        &self,
        inputs: &[T],
        rng: &mut G,
    ) -> Result<DirectProof, Error> {
        if inputs.len() > DirectProof::MAX_LABELS {
            return Err(Error::TooManyInputs);
        }
        let key = self.public_key();
        let coins = rng::numbers(rng, vole::coin_count(shape(key.key_size(), inputs.len())))?;
        let mut labels = Vec::with_capacity(inputs.len());
        for i in 0..inputs.len() {
            labels.push(self.label_of_point(key.point(inputs[i].as_ref())));
        }
        let relation = Lookup::new(key, inputs, &labels);
        let proof = vole::prove(&relation, &relation.witness(self), &coins)?;
        Ok(DirectProof { labels, proof })
    }
}

impl PublicKey {
    /// Checks a proof of knowledge of the secret key.
    pub fn verify_knowledge(&self, proof: &KeyProof) -> Result<(), Error> {
        vole::verify(&Knowledge { key: self }, &proof.0)
    }

    /// Checks a direct proof, and returns the label of each input.
    pub fn verify<'a, T: AsRef<[u8]>>(
        &self,
        inputs: &[T],
        proof: &'a DirectProof,
    ) -> Result<&'a [Label], Error> {
        if inputs.len() != proof.labels.len() {
            return Err(Error::InvalidProof);
        }
        vole::verify(&Lookup::new(self, inputs, &proof.labels), &proof.proof)?;
        Ok(&proof.labels)
    }
}

fn shape(size: KeySize, labels: usize) -> Shape {
    Shape {
        witness_bits: key_witness_bits(size) + labels * MIDPOINT_BITS,
        pads: 0,
    }
}

/// The statement that the witness opens a public key.
struct Knowledge<'a> {
    key: &'a PublicKey,
}

impl<R: Ring> Relation<R> for Knowledge<'_> {
    fn shape(&self) -> Shape {
        shape(self.key.key_size(), 0)
    }

    fn first_hash(&self, first: &First) -> Digest {
        hash::first_of_key(self.key.seed, &self.key.image.0, first)
    }

    fn constraints(&self, witness: &[R], _messages: &mut Receiver<R>) -> Vec<R> {
        let mut constraints = Vec::new();
        self.key.check_opening(witness, &mut constraints);
        constraints
    }
}

/// The statement that the witness opens a public key, and takes each point to its label.
struct Lookup {
    key: PublicKey,
    pairs: Vec<[Lanes; 2]>,
}

impl Lookup {
    fn new<T: AsRef<[u8]>>(key: &PublicKey, inputs: &[T], labels: &[Label]) -> Self {
        let mut pairs = Vec::with_capacity(inputs.len());
        for i in 0..inputs.len() {
            pairs.push([key.point(inputs[i].as_ref()).0, labels[i].element().0]);
        }
        let key = key.copied();
        Self { key, pairs }
    }

    /// The input and output of E for one pair.
    fn call(&self, i: usize) -> (Gf320, Gf320) {
        let (point, label) = (Gf320(self.pairs[i][0]), Gf320(self.pairs[i][1]));
        match self.key.parity() {
            Parity::Even => (point, label),
            Parity::Odd => (label, point),
        }
    }

    fn witness(&self, secret: &SecretKey) -> Vec<u64> {
        let size = self.key.key_size();
        let mut witness = bits::zeros(shape(size, self.pairs.len()).witness_bits);
        secret.put_witness(&mut witness, 0);
        for i in 0..self.pairs.len() {
            let (input, _) = self.call(i);
            let start = key_witness_bits(size) + i * MIDPOINT_BITS;
            secret.key.put_midpoint(&mut witness, start, input);
        }
        witness
    }
}

impl<R: Ring> Relation<R> for Lookup {
    fn shape(&self) -> Shape {
        shape(self.key.key_size(), self.pairs.len())
    }

    fn first_hash(&self, first: &First) -> Digest {
        hash::first_of_lookup(self.key.seed, &self.key.image.0, &self.pairs, first)
    }

    fn constraints(&self, witness: &[R], _messages: &mut Receiver<R>) -> Vec<R> {
        let size = self.key.key_size();
        let mut constraints = Vec::new();
        let opening = &witness[..key_witness_bits(size)];
        self.key.check_opening(opening, &mut constraints);
        let lifted = &witness[..lifted_key_bits(size)];
        for i in 0..self.pairs.len() {
            let (input, output) = self.call(i);
            let start = key_witness_bits(size) + i * MIDPOINT_BITS;
            let midpoint = &witness[start..start + MIDPOINT_BITS];
            check_call(size, lifted, input, output, midpoint, &mut constraints);
        }
        constraints
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::OsRng;

    /// Runs the prover on a claim that may be false, so that only the constraints can reject it.
    fn attempt(prover: &SecretKey, public_key: &PublicKey, label: Label) -> Result<(), Error> {
        let relation = Lookup::new(public_key, &["alice"], &[label]);
        let coins = rng::numbers(&mut OsRng, 14)?;
        let proof = vole::prove(&relation, &relation.witness(prover), &coins)?;
        vole::verify(&relation, &proof)
    }

    #[test]
    fn false_claims_fail() -> Result<(), Error> {
        for size in [KeySize::Bits128, KeySize::Bits136] {
            for parity in [Parity::Even, Parity::Odd] {
                let owner = SecretKey::generate(size, parity, &mut OsRng)?;
                let public_key = owner.public_key();
                let mut label = owner.label("alice");
                attempt(&owner, public_key, label)?;

                label.0[0] ^= 1;
                assert_eq!(attempt(&owner, public_key, label), Err(Error::InvalidProof));

                // This label fits the impostor's key, which does not open the public key.
                let impostor = SecretKey::generate(size, parity, &mut OsRng)?;
                let label = impostor.label_of_point(public_key.point(b"alice"));
                assert_eq!(
                    attempt(&impostor, public_key, label),
                    Err(Error::InvalidProof)
                );
            }
        }
        Ok(())
    }
}
