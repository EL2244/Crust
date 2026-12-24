//! The prover.
//!
//! Its branches and memory addresses depend on the parameters, the statement, the last hash of the
//! transcript and the challenge, all of which the verifier learns. They depend on nothing else.

use super::degree_check::Polynomial;
use super::line_check::Lines;
use super::params::Params;
use super::proof::{Proof, store_elements, store_garbled};
use super::salt::Salt;
use super::transcript::Transcript;
use super::vole::{Share, Vole};
use super::{MASKS, masks};
use crate::ascon::{RoundConstraints, Statement, WitnessBits};
use crate::oracle;
use crate::primitives::bits::store;
use crate::primitives::block::Block;

pub fn prove(params: Params, statement: &Statement, witness: &WitnessBits) -> Proof {
    let salt = &Salt::new(params, statement);
    let mut bytes = Vec::with_capacity(Proof::encoded_len(params));
    bytes.extend_from_slice(&statement.value);

    let offset = witness.head();
    let coin_key = oracle::coins(&salt.bytes, &offset.to_bytes());
    let coins = oracle::keystream(&oracle::aes256(&coin_key), 0, Params::MAX_TREES + MASKS);

    // The first message commits to the witness and the masks.
    let tops = tops(params, &coins, offset);
    let (vole, totals) = Vole::commit(params, salt, &tops);
    store_corrections(&mut bytes, &totals, witness);
    let intercepts = vole.witness_tags(params);
    let masks = masks::values(params, &totals, &coins[Params::MAX_TREES..]);
    let (mask_intercepts, garbled) = masks::garble(params, salt, &vole.rows, offset, &masks);
    store_garbled(&mut bytes, &garbled);
    let transcript = Transcript::first_message(salt, &vole.digest, &bytes);

    // The second is the line check.
    let lines = Lines::prove(&transcript, witness, &intercepts, &masks, &mask_intercepts);
    let transcript = transcript.second_message(&lines);

    // The third is the degree check.
    let constraints = RoundConstraints::new(statement);
    let polynomial = Polynomial::prove(
        &transcript,
        &constraints,
        witness,
        &intercepts,
        &masks,
        &mask_intercepts,
    );
    let (counter, challenge) = transcript.third_message(params, &polynomial).solve();

    store_elements(&mut bytes, &lines.slopes);
    store_elements(&mut bytes, &polynomial.coefficients);
    Vole::open(params, salt, &tops, challenge, &mut bytes);
    store(&mut bytes, challenge.bits(), params.challenge_bytes());
    store(&mut bytes, counter as u128, 4);
    Proof { params, bytes }
}

/// The top two nodes of each tree.
fn tops(params: Params, coins: &[Block], offset: Block) -> Vec<[Block; 2]> {
    let mut tops = Vec::new();
    for index in 0..params.tree_count() {
        tops.push([coins[index], coins[index] ^ offset]);
    }
    tops
}

/// Appends the witness plus each tree's total. The first 128 bits are zero, and are not sent.
fn store_corrections(bytes: &mut Vec<u8>, totals: &[Share], witness: &WitnessBits) {
    for index in 0..totals.len() {
        let mut correction = totals[index].witness;
        correction.add(witness);
        correction.store_tail(bytes);
    }
}

/// The same messages, opened at any challenge and counter.
#[cfg(test)]
pub(super) fn reopen(
    statement: &Statement,
    witness: &WitnessBits,
    proof: &Proof,
    counter: u32,
    challenge: super::params::Challenge,
) -> Proof {
    let params = proof.params;
    let salt = &Salt::new(params, statement);
    let offset = witness.head();
    let coin_key = oracle::coins(&salt.bytes, &offset.to_bytes());
    let coins = oracle::keystream(&oracle::aes256(&coin_key), 0, Params::MAX_TREES);
    let mut bytes = proof.first_message().to_vec();
    store_elements(&mut bytes, &proof.slopes());
    store_elements(&mut bytes, &proof.coefficients());
    let tops = tops(params, &coins, offset);
    Vole::open(params, salt, &tops, challenge, &mut bytes);
    store(&mut bytes, challenge.bits(), params.challenge_bytes());
    store(&mut bytes, counter as u128, 4);
    Proof { params, bytes }
}
