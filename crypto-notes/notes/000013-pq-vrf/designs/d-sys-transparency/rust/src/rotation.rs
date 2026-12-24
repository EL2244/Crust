//! Key rotation: relabelling without the names, and the list proof that auditors check.

use vrf_primitives::ascon::ROUNDS;

use crate::ascon::circuit::{add, add_constant, encrypt, scale};
use crate::ascon::constraints::{lifted_key_bits, push_key_bits};
use crate::bits;
use crate::field::Gf320;
use crate::hash::{self, Digest};
use crate::keys::{Affine, key_witness_bits};
use crate::list::{self, Builder, Circuit, MIN_LOG_ROWS, Rows, Trace, wires};
use crate::vole::{self, First, Prover, Receiver, Relation, Ring, Shape};
use crate::{CryptoRng, Error, KeySize, Label, Parity, PublicKey, SecretKey, rng};

const MAX_LOG_ROWS: usize = 20;

/// A proof that one shard of labels was rotated correctly. For 2^18 labels it takes 79,414 bytes,
/// or 79,392 with 128-bit keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RotationProof(vole::Proof);

impl RotationProof {
    /// Decodes a proof, whose length gives that of its shard.
    pub fn from_bytes(size: KeySize, bytes: &[u8]) -> Result<Self, Error> {
        let mut log_rows = MIN_LOG_ROWS;
        while log_rows < MAX_LOG_ROWS && shape(size, log_rows).proof_bytes() != bytes.len() {
            log_rows += 1;
        }
        Ok(Self(vole::Proof::from_bytes(shape(size, log_rows), bytes)?))
    }

    /// Encodes the proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.0.to_bytes()
    }
}

/// An auditor's view of the change from one key to the next.
///
/// Mark the odd and even generations by o and e, whichever came first. Two labels belong to the
/// same input exactly if `y_e = E_ke(γ·E_ko(y_o) + δ)`, where `γ = α_e/α_o` and `δ = γβ_o + β_e`
/// (Lemma 1).
///
/// The labels are proved in *shards*, whose lengths are powers of two from [`Self::MIN_SHARD`] to
/// [`Self::MAX_SHARD`]. Both parties can fill a short shard by repeating its last pair of labels.
pub struct Rotation {
    odd: PublicKey,
    even: PublicKey,
    old_parity: Parity,
    circuit: Circuit,
    circuit_digest: Digest,
}

impl Rotation {
    /// The fewest labels in a shard.
    pub const MIN_SHARD: usize = 1 << MIN_LOG_ROWS;
    /// The most labels in a shard. The prover needs about 1.3 kB for each, and the design uses 2^18.
    pub const MAX_SHARD: usize = 1 << MAX_LOG_ROWS;

    /// Builds the circuit for two keys.
    ///
    /// This checks their parity bits. Otherwise auditors and clients could be given different forms
    /// of the label, and every name would become absent.
    pub fn new(old: &PublicKey, new: &PublicKey) -> Result<Self, Error> {
        if old.key_size().bits() != new.key_size().bits() {
            return Err(Error::MixedKeySizes);
        }
        let (odd, even) = match (old.parity(), new.parity()) {
            (Parity::Odd, Parity::Even) => (old, new),
            (Parity::Even, Parity::Odd) => (new, old),
            _ => return Err(Error::SameParity),
        };
        let circuit = circuit(old.key_size(), &Affine::between(&odd.mask, &even.mask));
        Ok(Self {
            odd: odd.copied(),
            even: even.copied(),
            old_parity: old.parity(),
            circuit_digest: circuit.digest(),
            circuit,
        })
    }

    /// Checks that `old[i]` and `new[i]` are the labels of the same input, for every i.
    pub fn verify(&self, old: &[Label], new: &[Label], proof: &RotationProof) -> Result<(), Error> {
        vole::verify(&Shard::new(self, old, new)?, &proof.0)
    }

    fn key_size(&self) -> KeySize {
        self.odd.key_size()
    }
}

/// The server's side of a [`Rotation`]. It keeps its working memory from one shard to the next, and
/// erases it when it is dropped. A shard longer than all earlier ones frees the old memory as it is.
pub struct Rotator<'a> {
    old: &'a SecretKey,
    new: &'a SecretKey,
    /// Takes an input's old point to its new point.
    remask: Affine,
    rotation: Rotation,
    trace: Trace,
}

impl<'a> Rotator<'a> {
    /// Prepares to rotate between two keys of the same size and opposite parities.
    pub fn new(old: &'a SecretKey, new: &'a SecretKey) -> Result<Self, Error> {
        let rotation = Rotation::new(old.public_key(), new.public_key())?;
        let remask = Affine::between(&old.public_key().mask, &new.public_key().mask);
        let trace = Trace::new(&rotation.circuit);
        Ok(Self {
            old,
            new,
            remask,
            rotation,
            trace,
        })
    }

    /// The new label of whichever input had this old one.
    pub fn relabel(&self, old: &Label) -> Label {
        let point = self.old.point_of_label(old);
        self.new.label_of_point(self.remask.apply(point))
    }

    /// Proves that `new` is the relabelling of `old`. If it is not, the proof will not verify,
    /// and nothing is claimed about what it hides.
    pub fn prove<G: CryptoRng>(
        &mut self,
        old: &[Label],
        new: &[Label],
        rng: &mut G,
    ) -> Result<RotationProof, Error> {
        let shard = Shard::new(&self.rotation, old, new)?;
        let size = self.rotation.key_size();
        let shape = shape(size, shard.rows.log_len());
        let coins = rng::numbers(rng, vole::coin_count(shape))?;
        let (odd, even) = match self.rotation.old_parity {
            Parity::Odd => (self.old, self.new),
            Parity::Even => (self.new, self.old),
        };
        let mut witness = bits::zeros(shape.witness_bits);
        odd.put_witness(&mut witness, 0);
        even.put_witness(&mut witness, key_witness_bits(size));
        let mut key = bits::zeros(2 * size.bits());
        bits::put_all(&mut key, 0, &odd.key.words, size.bits());
        bits::put_all(&mut key, size.bits(), &even.key.words, size.bits());

        let prover = Prover::new(&shard, &witness, &coins);
        let mut sender = prover.sender(shape);
        let circuit = &self.rotation.circuit;
        list::prove(circuit, &mut self.trace, &shard.rows, &key, &mut sender);
        Ok(RotationProof(prover.finish(&shard, sender.sent)?))
    }
}

/// The circuit `E_ke(γ·E_ko(y_o) + δ) + y_e`, with the row (y_o, y_e) and the key (k_o, k_e).
fn circuit(size: KeySize, remask: &Affine) -> Circuit {
    let (lanes, bits) = (Gf320::BITS, size.bits());
    let mut builder = Builder::new(2 * lanes, 2 * bits);
    let mut state = wires(0, lanes);
    encrypt(&mut builder, &mut state, size, &wires(2 * lanes, bits));
    state = scale(&mut builder, &state, remask.factor);
    add_constant(&mut builder, &mut state, remask.offset);
    encrypt(
        &mut builder,
        &mut state,
        size,
        &wires(2 * lanes + bits, bits),
    );
    add(&mut builder, &mut state, 0, &wires(lanes, lanes));
    builder.finish(state)
}

fn shape(size: KeySize, log_rows: usize) -> Shape {
    Shape {
        witness_bits: 2 * key_witness_bits(size),
        pads: 2 * ROUNDS * list::messages_per_layer(log_rows, Gf320::BITS),
    }
}

/// The statement that the witness opens both public keys, and makes the circuit accept every row.
struct Shard<'a> {
    rotation: &'a Rotation,
    rows: Rows,
    rows_digest: Digest,
}

impl<'a> Shard<'a> {
    fn new(rotation: &'a Rotation, old: &[Label], new: &[Label]) -> Result<Self, Error> {
        let mut log_rows = MIN_LOG_ROWS;
        while log_rows < MAX_LOG_ROWS && 1 << log_rows != old.len() {
            log_rows += 1;
        }
        if 1 << log_rows != old.len() || old.len() != new.len() {
            return Err(Error::BadShard);
        }
        let (odd, even) = match rotation.old_parity {
            Parity::Odd => (old, new),
            Parity::Even => (new, old),
        };
        let mut rows = Vec::with_capacity(odd.len());
        for i in 0..odd.len() {
            let (a, b) = (odd[i].element().0, even[i].element().0);
            rows.push([a[0], a[1], a[2], a[3], a[4], b[0], b[1], b[2], b[3], b[4]]);
        }
        Ok(Self {
            rotation,
            rows: Rows::new(log_rows, &rows),
            rows_digest: hash::rows(&rows),
        })
    }
}

impl<R: Ring> Relation<R> for Shard<'_> {
    fn shape(&self) -> Shape {
        shape(self.rotation.key_size(), self.rows.log_len())
    }

    fn first_hash(&self, first: &First) -> Digest {
        let (odd, even) = (&self.rotation.odd, &self.rotation.even);
        hash::first_of_shard(
            &[odd.seed, even.seed],
            &[odd.image.0, even.image.0],
            &self.rotation.circuit_digest,
            &self.rows_digest,
            first,
        )
    }

    fn constraints(&self, witness: &[R], messages: &mut Receiver<R>) -> Vec<R> {
        let size = self.rotation.key_size();
        let len = key_witness_bits(size);
        let (odd, even) = (&witness[..len], &witness[len..]);
        let (mut key, mut constraints) = (Vec::new(), Vec::new());
        self.rotation.odd.check_opening(odd, &mut constraints);
        self.rotation.even.check_opening(even, &mut constraints);
        push_key_bits(&odd[..lifted_key_bits(size)], &mut key);
        push_key_bits(&even[..lifted_key_bits(size)], &mut key);
        let circuit = &self.rotation.circuit;
        list::constraints(circuit, &self.rows, &key, messages, &mut constraints);
        constraints
    }
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;
    use crate::OsRng;
    use crate::field::Gf128;
    use crate::vole::Sender;

    /// The list is consistent with the prover's keys, so only the key's opening can reject it.
    #[test]
    fn a_key_that_does_not_open_its_public_key_fails() -> Result<(), Error> {
        for substituted in 0..2 {
            let first = SecretKey::generate(KeySize::Bits136, Parity::Odd, &mut OsRng)?;
            let mut keys = [first.generate_next(&mut OsRng)?, first];
            keys[substituted].key = keys[0].generate_next(&mut OsRng)?.key;
            let [old, new] = keys
                .each_ref()
                .map(|key| vec![key.label("alice"); Rotation::MIN_SHARD]);
            let mut rotator = Rotator::new(&keys[0], &keys[1])?;
            let proof = rotator.prove(&old, &new, &mut OsRng)?;
            assert_eq!(
                rotator.rotation.verify(&old, &new, &proof),
                Err(Error::InvalidProof)
            );
        }
        Ok(())
    }

    /// The counterpart of `python3 ref.py time ascon 18`.
    #[test]
    #[ignore = "a timing, to be run with --release and --nocapture"]
    fn time_the_bare_sumcheck() -> Result<(), Error> {
        const ROWS: u32 = 1 << 18;
        let odd = SecretKey::generate(KeySize::Bits128, Parity::Odd, &mut OsRng)?;
        let even = odd.generate_next(&mut OsRng)?;
        let labels =
            |key: &SecretKey| Vec::from_iter((0..ROWS).map(|i| key.label(i.to_le_bytes())));
        let Rotator {
            rotation,
            mut trace,
            ..
        } = Rotator::new(&odd, &even)?;
        let rows = Shard::new(&rotation, &labels(&odd), &labels(&even))?.rows;
        let key = [&odd.key.words[..2], &even.key.words[..2]].concat();
        let pads = vec![Gf128::zero(); shape(KeySize::Bits128, rows.log_len()).pads];

        let mut times = [0, 1, 2, 3, 4].map(|run| {
            let mut sender = Sender::new([run; 32], pads.clone());
            let start = Instant::now();
            list::prove(&rotation.circuit, &mut trace, &rows, &key, &mut sender);
            start.elapsed() / ROWS
        });
        times.sort();
        println!("sumcheck, for each row: median {:?} of {times:?}", times[2]);
        Ok(())
    }
}
