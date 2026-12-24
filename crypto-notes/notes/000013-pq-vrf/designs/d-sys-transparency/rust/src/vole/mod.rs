//! The *plain* VOLE-in-the-head proof, with residue masks, on FAEST's tree.
//!
//! The protocol is in section 1 of d-symmetric's proofs.md. This design adds *pads*: further masks
//! that hide the messages of an inner protocol, whose verifier then becomes part of the constraints.
//!
//! The committed values are, in order, the witness bits, the masks that blind the final
//! polynomial, the pads, and the masks of the line check.

mod channel;
mod expansion;
mod gadget;
mod params;
mod proof;
mod ring;
mod tree;

pub use channel::{Receiver, Sender};
pub use proof::{First, Proof, Shape};
pub use ring::{Polynomial, Ring};

use crate::Error;
use crate::bits::{self, Bit};
use crate::field::Gf128;
use crate::hash::{self, Digest};
use expansion::Expansion;
use gadget::{DELTA_FORMS, MASK_FORMS, PRODUCTS};
use params::{
    BLINDERS, CHECKS, DEGREE, DELTA_BITS, GRINDING_BITS, GROUP_BITS, GROUP_SIZE, GROUPS,
    MAX_OPENED_SEEDS,
};

/// A statement about committed bits, whose constraints are evaluated in `R`.
pub trait Relation<R> {
    fn shape(&self) -> Shape;

    /// Hashes everything on which the constraints depend, and then the first message.
    fn first_hash(&self, first: &First) -> Digest;

    /// Values of degree at most [`DEGREE`] that all vanish if the statement holds.
    fn constraints(&self, witness: &[R], messages: &mut Receiver<R>) -> Vec<R>;
}

/// The number of random 128-bit words that a proof takes.
pub fn coin_count(shape: Shape) -> usize {
    2 + shape.masks()
}

/// A prover that has sent its first two messages. The inner protocol comes next.
pub struct Prover {
    salt: u128,
    tree: Vec<Option<u128>>,
    first: First,
    values: Vec<Gf128>,
    tags: Vec<Gf128>,
    line_slopes: Vec<Gf128>,
    second: Digest,
}

impl Prover {
    /// Commits to the witness and the masks, and runs the line check.
    pub fn new<T: Relation<Polynomial>>(relation: &T, witness: &[u64], coins: &[u128]) -> Self {
        let shape = relation.shape();
        let salt = coins[0];
        let tree = tree::grow(salt, &[1], &[coins[1]]);
        let expansion = Expansion::new(shape, salt, &tree, 0);
        let mut values = Vec::new();
        for i in 0..shape.witness_bits {
            values.push(Gf128::from_bit(Bit::of(witness, i)));
        }
        for i in 0..shape.masks() {
            values.push(expansion.mask(i, coins[2 + i]));
        }
        let masks = &values[shape.witness_bits..];
        let (mut shares, mut garbled) = (Vec::new(), Vec::new());
        for product in 0..PRODUCTS {
            let mut label = expansion.label(DELTA_FORMS[product]);
            let if_zero = hash_label(shape, salt, product, &label);
            bits::add(&mut label, witness);
            let mut sum = hash_label(shape, salt, product, &label);
            bits::add(&mut sum, &if_zero);
            add_form(&mut sum, MASK_FORMS[product], masks);
            garbled.push(sum);
            shares.push(if_zero);
        }
        let tags = expansion.tags(&shares);
        let first = First {
            salt,
            layout: shape.layout(),
            corrections: expansion.corrections(witness),
            commitments: expansion.commitments,
            garbled,
        };
        let digest = relation.first_hash(&first);
        let line_slopes = line_check(&digest, &values);
        let second = second_hash(&digest, &line_slopes, &line_check(&digest, &tags));
        Self {
            salt,
            tree,
            first,
            values,
            tags,
            line_slopes,
            second,
        }
    }

    /// The channel of the inner protocol.
    pub fn sender(&self, shape: Shape) -> Sender {
        let start = shape.first_pad();
        Sender::new(self.second, self.values[start..start + shape.pads].to_vec())
    }

    /// Ends the proof, given the messages that its constraints will receive. A false statement
    /// gives a proof that does not verify.
    pub fn finish<T: Relation<Polynomial>>(
        self,
        relation: &T,
        messages: Vec<Gf128>,
    ) -> Result<Proof, Error> {
        // Third message: a polynomial in Δ, whose top coefficient is zero if the constraints hold.
        let shape = relation.shape();
        let mut lines = Vec::new();
        for i in 0..self.values.len() {
            lines.push(Polynomial::committed(self.values[i], self.tags[i]));
        }
        let (transcript, batched) = batch(relation, &self.second, &messages, &lines);
        let mut polynomial = Vec::new();
        for power in 0..DEGREE {
            polynomial.push(batched.coefficients[DEGREE - power]);
        }
        for power in 0..BLINDERS {
            let blinder = shape.witness_bits + power;
            polynomial[power] = polynomial[power].add(self.tags[blinder]);
            polynomial[power + 1] = polynomial[power + 1].add(self.values[blinder]);
        }
        let third = hash::third(&transcript, &numbers(&polynomial));

        // The opening.
        let Some((counter, challenge)) = search(&third) else {
            return Err(Error::NoChallenge);
        };
        let copath = tree::copath(challenge);
        let mut seeds = vec![0; MAX_OPENED_SEEDS];
        for i in 0..copath.len() {
            if let Some(seed) = self.tree[copath[i]] {
                seeds[i] = seed;
            }
        }
        let mut hidden_commitments = Vec::new();
        for group in 0..GROUPS {
            let index = group * GROUP_SIZE + tree::hidden_index(challenge, group);
            hidden_commitments.push(self.first.commitments[index]);
        }

        Ok(Proof {
            shape,
            corrections: self.first.corrections,
            garbled: self.first.garbled,
            line_slopes: self.line_slopes,
            messages,
            coefficients: polynomial[1..].to_vec(),
            seeds,
            hidden_commitments,
            challenge,
            salt: self.salt,
            counter,
        })
    }
}

/// Proves a relation that has no inner protocol.
pub fn prove<T: Relation<Polynomial>>(
    relation: &T,
    witness: &[u64],
    coins: &[u128],
) -> Result<Proof, Error> {
    Prover::new(relation, witness, coins).finish(relation, Vec::new())
}

/// Verifies a proof, by recomputing what the prover left out and arriving at the same challenge.
pub fn verify<T: Relation<Gf128>>(relation: &T, proof: &Proof) -> Result<(), Error> {
    let (shape, salt, challenge) = (proof.shape, proof.salt, proof.challenge);
    let expected = relation.shape();
    if shape.witness_bits != expected.witness_bits || shape.pads != expected.pads {
        return Err(Error::InvalidProof);
    }
    let copath = tree::copath(challenge);
    if copath.len() > MAX_OPENED_SEEDS || !all_zero(&proof.seeds[copath.len()..]) {
        return Err(Error::InvalidProof);
    }
    // We divide by Δ.
    let delta = gadget::lift(challenge);
    if delta.is_zero() {
        return Err(Error::InvalidProof);
    }

    let tree = tree::grow(salt, &copath, &proof.seeds);
    let mut expansion = Expansion::new(shape, salt, &tree, challenge);
    expansion.correct(challenge, &proof.hidden_commitments, &proof.corrections);
    let mut shares = Vec::new();
    for product in 0..PRODUCTS {
        let form = DELTA_FORMS[product];
        let mut share = hash_label(shape, salt, product, &expansion.label(form));
        if Bit::dot(form, challenge).is_set() {
            bits::add(&mut share, &proof.garbled[product]);
        }
        shares.push(share);
    }
    let tags = expansion.tags(&shares);
    let first = relation.first_hash(&First {
        salt,
        layout: shape.layout(),
        commitments: expansion.commitments,
        corrections: proof.corrections.clone(),
        garbled: proof.garbled.clone(),
    });

    let mut intercepts = line_check(&first, &tags);
    for i in 0..CHECKS {
        intercepts[i] = intercepts[i].add(proof.line_slopes[i].mul(delta));
    }
    let second = second_hash(&first, &proof.line_slopes, &intercepts);

    let z = delta.invert();
    let mut committed = Vec::new();
    for i in 0..tags.len() {
        committed.push(tags[i].mul(z));
    }
    let (transcript, batched) = batch(relation, &second, &proof.messages, &committed);
    // Solve Δ^9·batched + Σ Δ^s·(tag of blinder s) = A(Δ) for A(0), by Horner's rule.
    let mut constant = batched.mul(delta);
    for i in 0..BLINDERS {
        let power = BLINDERS - 1 - i;
        let sum = constant.add(proof.coefficients[power]);
        constant = sum.mul(delta).add(tags[shape.witness_bits + power]);
    }
    let mut polynomial = Vec::new();
    polynomial.push(constant);
    polynomial.extend_from_slice(&proof.coefficients);
    let third = hash::third(&transcript, &numbers(&polynomial));

    let last = hash::last(&third, proof.counter);
    if last[0] == challenge && has_work(last[1]) {
        Ok(())
    } else {
        Err(Error::InvalidProof)
    }
}

fn all_zero(numbers: &[u128]) -> bool {
    let mut union = 0;
    for i in 0..numbers.len() {
        union |= numbers[i];
    }
    union == 0
}

/// Field elements as arguments of the hash.
fn numbers(elements: &[Gf128]) -> Vec<u128> {
    let mut numbers = Vec::with_capacity(elements.len());
    for i in 0..elements.len() {
        numbers.push(elements[i].bits());
    }
    numbers
}

/// Hashes the garbling label of one product to a bit for each mask.
fn hash_label(shape: Shape, salt: u128, product: usize, label: &[u64]) -> Vec<u64> {
    let words = hash::label(salt, product, label, bits::words(shape.masks()));
    bits::cut(&words, shape.masks())
}

/// Adds the value of a form on each mask.
fn add_form(string: &mut [u64], form: u128, masks: &[Gf128]) {
    for i in 0..masks.len() {
        bits::put(string, i, Bit::dot(form, masks[i].bits()));
    }
}

/// Random combinations of a column of values or tags, each hidden by one of its last entries.
fn line_check(first: &Digest, column: &[Gf128]) -> Vec<Gf128> {
    let checked = column.len() - CHECKS;
    let mut sums = Vec::new();
    for row in 0..CHECKS {
        let mut sum = column[checked + row];
        for i in 0..checked {
            let entry = Gf128::new(hash::line(first, row, i));
            sum = sum.add(entry.mul(column[i]));
        }
        sums.push(sum);
    }
    sums
}

fn second_hash(first: &Digest, slopes: &[Gf128], intercepts: &[Gf128]) -> Digest {
    hash::second(first, &numbers(slopes), &numbers(intercepts))
}

/// Combines the relation's constraints with those that make the witness Boolean. Also returns the
/// transcript after the inner protocol, from which the combination is drawn.
fn batch<R: Ring, T: Relation<R>>(
    relation: &T,
    second: &Digest,
    messages: &[Gf128],
    committed: &[R],
) -> (Digest, R) {
    let shape = relation.shape();
    let witness = &committed[..shape.witness_bits];
    let start = shape.first_pad();
    let pads = committed[start..start + shape.pads].to_vec();
    let mut receiver = Receiver::new(*second, messages.to_vec(), pads);
    let mut constraints = relation.constraints(witness, &mut receiver);
    for i in 0..witness.len() {
        constraints.push(witness[i].times(witness[i]).plus(witness[i]));
    }

    let transcript = receiver.transcript;
    let mut sum = R::constant(Gf128::zero());
    for i in 0..constraints.len() {
        let weight = Gf128::new(hash::weight(&transcript, i));
        sum = sum.plus(constraints[i].scale(weight));
    }
    (transcript, sum)
}

fn has_work(work: u128) -> bool {
    work % (1 << GRINDING_BITS) == 0
}

/// The first counter that meets the proof of work, with a nonzero Δ and a short opening. One in a
/// few thousand does.
fn search(third: &Digest) -> Option<(u32, u128)> {
    let mut counter: u64 = 0;
    while counter < 1 << 32 {
        let last = hash::last(third, counter as u32);
        if has_work(last[1]) && is_usable(last[0]) {
            return Some((counter as u32, last[0]));
        }
        counter += 1;
    }
    None
}

fn is_usable(challenge: u128) -> bool {
    challenge % (1 << DELTA_BITS) != 0 && tree::copath(challenge).len() <= MAX_OPENED_SEEDS
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Eight bits and no further constraint.
    struct Byte;

    impl<R: Ring> Relation<R> for Byte {
        fn shape(&self) -> Shape {
            Shape {
                witness_bits: 8,
                pads: 0,
            }
        }

        fn first_hash(&self, first: &First) -> Digest {
            hash::first_of_key(0, &[0; 5], first)
        }

        fn constraints(&self, _: &[R], _: &mut Receiver<R>) -> Vec<R> {
            Vec::new()
        }
    }

    /// An honest proof, opened at the first usable counter whose work is as asked.
    fn opened(work: bool) -> Proof {
        let coins: Vec<u128> = (1..15).collect();
        let prover = Prover::new(&Byte, &[0x5a], &coins);
        let mut proof = prove(&Byte, &[0x5a], &coins).unwrap();
        let lines = prover.values.iter().zip(&prover.tags);
        let lines: Vec<_> = lines.map(|(&x, &v)| Polynomial::committed(x, v)).collect();
        let (transcript, batched) = batch(&Byte, &prover.second, &[], &lines);
        let constant = batched.coefficients[DEGREE].add(prover.tags[8]);
        let polynomial = [&[constant], &proof.coefficients[..]].concat();
        let third = hash::third(&transcript, &numbers(&polynomial));

        let fits = |last: [u128; 2]| has_work(last[1]) == work && is_usable(last[0]);
        proof.counter = (0..).find(|&i| fits(hash::last(&third, i))).unwrap();
        proof.challenge = hash::last(&third, proof.counter)[0];
        proof.seeds = vec![0; MAX_OPENED_SEEDS];
        for (seed, node) in proof.seeds.iter_mut().zip(tree::copath(proof.challenge)) {
            *seed = prover.tree[node].unwrap();
        }
        for group in 0..GROUPS {
            let index = group * GROUP_SIZE + tree::hidden_index(proof.challenge, group);
            proof.hidden_commitments[group] = prover.first.commitments[index];
        }
        proof
    }

    #[test]
    fn the_proof_of_work_is_checked() {
        assert_eq!(verify(&Byte, &opened(true)), Ok(()));
        assert_eq!(verify(&Byte, &opened(false)), Err(Error::InvalidProof));
    }

    #[test]
    fn the_bound_on_opened_seeds_is_exact() {
        let opening = |count: usize| {
            let fits = |challenge: &u128| tree::copath(*challenge).len() == count;
            (0..)
                .map(|i| hash::last(&[0; 32], i)[0])
                .find(fits)
                .unwrap()
        };
        assert!(is_usable(opening(MAX_OPENED_SEEDS)));
        assert!(!is_usable(opening(MAX_OPENED_SEEDS + 1)));
    }

    #[test]
    fn each_spare_seed_is_checked() {
        assert!(all_zero(&[]) && all_zero(&[0; 3]));
        for i in 0..3 * 128 {
            let mut seeds = [0; 3];
            seeds[i / 128] = 1 << (i % 128);
            assert!(!all_zero(&seeds));
        }
    }

    #[test]
    fn a_zero_challenge_is_not_usable() {
        assert!(!is_usable(0) && !is_usable(1 << DELTA_BITS));
    }
}
