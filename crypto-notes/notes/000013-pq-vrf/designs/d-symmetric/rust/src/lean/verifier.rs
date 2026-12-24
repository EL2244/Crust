//! The verifier.
//!
//! The proof omits the opened leaves' commitments, the lines' intercepts and the polynomial's
//! constant term. The verifier computes the values that would satisfy each check, and accepts if
//! the transcript and the counter then give the proof's challenge.

use super::degree_check::Polynomial;
use super::line_check::Lines;
use super::proof::Proof;
use super::salt::Salt;
use super::transcript::Transcript;
use super::vole::Vole;
use super::{crt, masks};
use crate::Error;
use crate::ascon::{RoundConstraints, Statement};
use crate::primitives::bits::combine;
use crate::primitives::field::Gf128;

pub fn verify(statement: &Statement, proof: &Proof) -> Result<(), Error> {
    let params = proof.params;
    let Some(challenge) = proof.challenge() else {
        return Err(Error::MalformedChallenge);
    };
    let salt = &Salt::new(params, statement);
    let delta = Gf128::new(combine(&crt::lifts(params), challenge.bits()));

    let vole = Vole::reconstruct(salt, proof, challenge);
    let tags = vole.witness_tags(params);
    let mask_tags = masks::evaluate(params, salt, &vole.rows, &proof.garbled(), challenge);
    let transcript = Transcript::first_message(salt, &vole.digest, proof.first_message());

    let lines = Lines::recover(&transcript, proof.slopes(), &tags, &mask_tags, delta);
    let transcript = transcript.second_message(&lines);

    let constraints = RoundConstraints::new(statement);
    let polynomial = Polynomial::recover(
        &transcript,
        &constraints,
        proof.coefficients(),
        &tags,
        &mask_tags,
        delta,
    );
    let puzzle = transcript.third_message(params, &polynomial);

    match puzzle.challenge(proof.counter()) {
        Some(found) if found.bits() == challenge.bits() => Ok(()),
        _ => Err(Error::InvalidProof),
    }
}

/// The honest prover is run on false claims. Unlike a tampered proof, the result has a consistent
/// transcript and a valid proof of work, so only the algebraic checks can catch it.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascon::{Key, KeyCommitment, WitnessBits};
    use crate::lean::params::Challenge;
    use crate::lean::prover::reopen;
    use crate::lean::transcript::Puzzle;
    use crate::lean::{Params, prove};

    const KEY: Key = Key {
        k1: 0x0123_4567_89ab_cdef,
        k2: 0x0f1e_2d3c_4b5a_6978,
        k3: 0xa5,
    };

    fn evaluate(key: Key) -> Statement<'static> {
        Statement::evaluate(KeyCommitment::new(&[1; 16], KEY), b"input", key)
    }

    fn accepts(statement: &Statement, witness: &WitnessBits) -> bool {
        verify(statement, &prove(Params::Fast, statement, witness)).is_ok()
    }

    #[test]
    fn accepts_the_true_claim() {
        let statement = evaluate(KEY);
        assert!(accepts(&statement, &statement.witness(KEY)));
    }

    #[test]
    fn rejects_a_false_value() {
        for lane in 0..5 {
            let mut statement = evaluate(KEY);
            statement.value[8 * lane] ^= 1;
            assert!(!accepts(&statement, &statement.witness(KEY)));
        }
    }

    #[test]
    fn rejects_a_key_that_does_not_open_the_public_key() {
        for other in [
            Key { k1: 0, ..KEY },
            Key { k2: 0, ..KEY },
            Key { k3: 0, ..KEY },
        ] {
            let statement = evaluate(other);
            assert!(!accepts(&statement, &statement.witness(other)));
        }
    }

    #[test]
    fn rejects_a_wrong_bit_in_any_lane_of_the_witness() {
        let statement = evaluate(KEY);
        for bit in (3..WitnessBits::LEN).step_by(64) {
            let mut witness = statement.witness(KEY);
            witness.0[bit / 128] ^= 1 << (bit % 128);
            assert!(!accepts(&statement, &witness));
        }
    }

    /// The proof of work of an honest proof, by the steps of `verify`.
    fn puzzle(statement: &Statement, proof: &Proof) -> Puzzle {
        let (params, challenge) = (proof.params, proof.challenge().unwrap());
        let salt = &Salt::new(params, statement);
        let delta = Gf128::new(combine(&crt::lifts(params), challenge.bits()));
        let vole = Vole::reconstruct(salt, proof, challenge);
        let tags = vole.witness_tags(params);
        let masks = masks::evaluate(params, salt, &vole.rows, &proof.garbled(), challenge);
        let transcript = Transcript::first_message(salt, &vole.digest, proof.first_message());
        let lines = Lines::recover(&transcript, proof.slopes(), &tags, &masks, delta);
        let transcript = transcript.second_message(&lines);
        let constraints = RoundConstraints::new(statement);
        let sent = proof.coefficients();
        let polynomial = Polynomial::recover(&transcript, &constraints, sent, &tags, &masks, delta);
        transcript.third_message(params, &polynomial)
    }

    /// An opening at another challenge keeps the transcript, so only the last comparison sees it.
    #[test]
    fn rejects_an_opening_at_a_challenge_that_differs_in_one_bit() {
        let statement = evaluate(KEY);
        let witness = statement.witness(KEY);
        for params in Params::ALL {
            let proof = prove(params, &statement, &witness);
            let (counter, challenge) = (proof.counter(), proof.challenge().unwrap());
            let again = reopen(&statement, &witness, &proof, counter, challenge);
            assert_eq!(again, proof);
            let last = params.challenge_bits() - 1;
            let step = if params == Params::Fast { 1 } else { last };
            for bit in (0..=last).step_by(step) {
                let other = Challenge::new(params, challenge.bits() ^ 1 << bit).unwrap();
                let opened = reopen(&statement, &witness, &proof, counter, other);
                let found = puzzle(&statement, &opened).challenge(counter);
                assert_eq!(found.unwrap().bits(), challenge.bits());
                assert_eq!(verify(&statement, &opened), Err(Error::InvalidProof));
            }
        }
    }

    #[test]
    fn accepts_an_opening_at_a_counter_just_when_it_passes_the_proof_of_work() {
        let statement = evaluate(KEY);
        let witness = statement.witness(KEY);
        let proof = prove(Params::Fast, &statement, &witness);
        let puzzle = puzzle(&statement, &proof);
        let first = proof.counter();
        let second = (first + 1..).find(|&c| puzzle.challenge(c).is_some());
        let second = second.unwrap();
        for counter in [first, first + 1, second - 1, second, second + 1, u32::MAX] {
            let challenge = puzzle.challenge_without_work(counter).unwrap();
            let opened = reopen(&statement, &witness, &proof, counter, challenge);
            let valid = counter == first || counter == second;
            assert_eq!(verify(&statement, &opened).is_ok(), valid);
        }
    }
}
