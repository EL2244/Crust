//! VOLE-in-the-head with residue masks.
//!
//! This is the protocol, with the fresh coins and the chain of digests h0 to h3
//! that section 1 of `designs/d-ring/proofs.md` adds.
//!
//! 1. The prover commits to a line for each witness bit and each mask.
//! 2. Given a matrix R, it claims that four combinations of the tags equal αΔ + β.
//! 3. Given weights χ, it claims that the masked sum of the constraints equals
//!    A(Δ), for a polynomial A of degree below d.
//! 4. Given Δ, it opens the tree.
//!
//! The verifier solves the two claims for β and A(0), which are hashed but not
//! sent, and accepts if the digests lead back to Δ.
//!
//! A constraint φ made homogeneous is Δ^d·φ(tags/Δ). So both sides evaluate the
//! plain constraints, at `slopes + z·intercepts`, where z stands for 1/Δ.

pub mod challenge;
mod gadget;
pub mod masks;
pub mod tree;
mod vole;

#[cfg(test)]
mod tests;

use self::challenge::Challenge;
use self::masks::Masks;
use self::tree::{Opening, SeedTree};
use self::vole::TapeSums;
use crate::circuit::{Constraints, Witness};
use crate::params::*;
use crate::primitives::bits::read_block;
use crate::primitives::field::{Gf128, dot};
use crate::primitives::secret::SecretBuffer;
use crate::proof::FirstMessage;
use crate::{Error, Proof, Statement, oracle};

/// The lines are ordered as witness bits, masks for A, and masks for the line check.
const LINES: usize = WITNESS_BITS + MASKS;

/// The number of columns of R.
const COLUMNS: usize = LINES - LINE_CHECKS;

/// The number of entries of R.
pub const MATRIX_LEN: usize = LINE_CHECKS * COLUMNS;

pub fn prove(
    statement: &Statement<'_>,
    value: &Lanes,
    witness: &Witness,
    coins: &[u8; COIN_BYTES],
) -> Result<Proof, Error> {
    let salt = read_block(coins, 0);
    let top = [read_block(coins, 128), read_block(coins, 256)];
    let h0 = oracle::statement(statement, value, salt);

    // First message.
    let tree = SeedTree::new(statement.suite, h0, &top);
    let (sums, commitments) = TapeSums::new(&tree);
    let masks = Masks::new(&h0, &sums, &witness.0, &coins[3 * 16..]);
    let slopes = slopes(witness, &masks.slopes);
    let intercepts = all_lines(&sums, &masks.intercepts);
    let first_message = FirstMessage {
        corrections: sums.corrections(&witness.0),
        garbled: masks.garbled,
    };
    let h1 = oracle::first_message(&h0, &commitments, &first_message.to_bytes());

    // Second message.
    let matrix = oracle::line_matrix(statement.suite, &h1);
    let alpha = line_check(&matrix, &slopes.0);
    let beta = line_check(&matrix, &intercepts.0);
    let h2 = oracle::second_message(&h1, &alpha, &beta);

    // Third message.
    let constraints = Constraints::new(statement, value, &h2);
    let along = interpolate(&evaluate_along(&constraints, &slopes.0, &intercepts.0));
    let (polynomial, a_0) = mask_polynomial(&along, &masks);
    let h3 = oracle::third_message(&h2, &polynomial, a_0);

    // Opening. From here on, branches and addresses depend on the public challenge.
    let Some((counter, challenge)) = Challenge::grind(&h3) else {
        return Err(Error::NoChallenge);
    };
    Ok(Proof {
        value: *value,
        salt,
        first_message,
        alpha,
        polynomial,
        opening: tree.open(challenge, &commitments),
        counter,
    })
}

#[must_use]
pub fn verify(statement: &Statement<'_>, proof: &Proof) -> bool {
    let (first_message, opening) = (&proof.first_message, &proof.opening);
    let challenge = opening.challenge;
    let delta = challenge.delta();
    let h0 = oracle::statement(statement, &proof.value, proof.salt);

    // First message.
    let tree = SeedTree::from_opening(statement.suite, h0, opening);
    let (mut sums, mut commitments) = TapeSums::new(&tree);
    fill_in_hidden(&mut commitments, opening);
    sums.correct(&first_message.corrections, challenge);
    let mask_tags = masks::tags(&h0, &sums, &first_message.garbled, challenge);
    let tags = all_lines(&sums, &mask_tags);
    let h1 = oracle::first_message(&h0, &commitments, &first_message.to_bytes());

    // Second message.
    let matrix = oracle::line_matrix(statement.suite, &h1);
    let beta = solve_for_beta(line_check(&matrix, &tags.0), &proof.alpha, delta);
    let h2 = oracle::second_message(&h1, &proof.alpha, &beta);

    // Third message.
    let point = scale(delta.invert(), &tags.0);
    let sum = Constraints::new(statement, &proof.value, &h2).evaluate(&point);
    let a_0 = solve_for_constant(sum, &proof.polynomial, &mask_tags, delta);
    let h3 = oracle::third_message(&h2, &proof.polynomial, a_0);

    challenge.follows(&h3, proof.counter)
}

/// The verifier takes the hidden leaves' commitments from its opening.
fn fill_in_hidden(commitments: &mut [Digest], opening: &Opening) {
    for group in 0..GROUPS {
        let index = opening.challenge.hidden_leaf(group);
        commitments[(group << INDEX_BITS) + index] = opening.hidden_commitments[group];
    }
}

/// Gathers the slopes of all lines.
fn slopes(witness: &Witness, masks: &[Gf128; MASKS]) -> SecretBuffer<Gf128> {
    let mut lines = SecretBuffer::filled(Gf128::ZERO, LINES);
    for column in 0..WITNESS_BITS {
        lines.0[column] = Gf128::from_bit(witness.0.get(column));
    }
    lines.0[WITNESS_BITS..].copy_from_slice(masks);
    lines
}

/// Gathers the intercepts or the tags of all lines.
fn all_lines(sums: &TapeSums, masks: &[Gf128; MASKS]) -> SecretBuffer<Gf128> {
    let mut lines = SecretBuffer::filled(Gf128::ZERO, LINES);
    for column in 0..WITNESS_BITS {
        lines.0[column] = sums.witness_tag(column);
    }
    lines.0[WITNESS_BITS..].copy_from_slice(masks);
    lines
}

/// R·Q + Q′, where Q′ is the last four entries and Q the others.
fn line_check(matrix: &[Gf128], lines: &[Gf128]) -> [Gf128; LINE_CHECKS] {
    let mut sums = [Gf128::ZERO; LINE_CHECKS];
    for i in 0..LINE_CHECKS {
        let row = &matrix[i * COLUMNS..(i + 1) * COLUMNS];
        sums[i] = dot(row, &lines[..COLUMNS]) + lines[COLUMNS + i];
    }
    sums
}

/// β = R·Q + Q′ + αΔ.
fn solve_for_beta(
    mut sums: [Gf128; LINE_CHECKS],
    alpha: &[Gf128; LINE_CHECKS],
    delta: Gf128,
) -> [Gf128; LINE_CHECKS] {
    for i in 0..LINE_CHECKS {
        sums[i] += alpha[i] * delta;
    }
    sums
}

/// Horner's rule gives Δ^d·φ(tags/Δ) + Σ Δ^i·(tag of mask i) + A(Δ) − A(0).
fn solve_for_constant(
    sum: Gf128,
    polynomial: &[Gf128; DEGREE - 1],
    mask_tags: &[Gf128; MASKS],
    delta: Gf128,
) -> Gf128 {
    let mut a_0 = sum * delta;
    for i in 0..POLYNOMIAL_MASKS {
        a_0 = (a_0 + polynomial[i]) * delta + mask_tags[POLYNOMIAL_MASKS - 1 - i];
    }
    a_0
}

/// The tags of the witness, times z.
fn scale(z: Gf128, tags: &[Gf128]) -> Vec<Gf128> {
    let mut point = Vec::with_capacity(WITNESS_BITS);
    for column in 0..WITNESS_BITS {
        point.push(z * tags[column]);
    }
    point
}

/// The constraints at `slopes + z·intercepts`, for the elements z numbered 1 to d.
/// At z = 0 they vanish.
fn evaluate_along(
    constraints: &Constraints,
    slopes: &[Gf128],
    intercepts: &[Gf128],
) -> [Gf128; DEGREE + 1] {
    let mut values = [Gf128::ZERO; DEGREE + 1];
    let mut point = SecretBuffer::filled(Gf128::ZERO, WITNESS_BITS);
    for i in 1..DEGREE + 1 {
        for column in 0..WITNESS_BITS {
            point.0[column] = slopes[column] + Gf128(i as u128) * intercepts[column];
        }
        values[i] = constraints.evaluate(&point.0);
    }
    values
}

/// The coefficients, lowest first, of the polynomial of degree d that vanishes at
/// zero and has the given values at the elements numbered 1 to d.
fn interpolate(values: &[Gf128; DEGREE + 1]) -> [Gf128; DEGREE + 1] {
    let mut coefficients = [Gf128::ZERO; DEGREE + 1];
    for i in 1..DEGREE + 1 {
        let (numerator, denominator) = lagrange(i);
        let scale = values[i] * denominator.invert();
        for k in 0..DEGREE + 1 {
            coefficients[k] += scale * numerator[k];
        }
    }
    coefficients
}

/// The Lagrange polynomial of point i.
fn lagrange(i: usize) -> ([Gf128; DEGREE + 1], Gf128) {
    let mut numerator = [Gf128::ZERO; DEGREE + 1];
    numerator[0] = Gf128::ONE;
    let mut denominator = Gf128::ONE;
    for j in 0..DEGREE + 1 {
        if j != i {
            numerator = times_linear(&numerator, Gf128(j as u128));
            denominator = denominator * (Gf128(i as u128) + Gf128(j as u128));
        }
    }
    (numerator, denominator)
}

/// The product with X + root, of a polynomial of degree below d.
fn times_linear(polynomial: &[Gf128; DEGREE + 1], root: Gf128) -> [Gf128; DEGREE + 1] {
    let mut product = [Gf128::ZERO; DEGREE + 1];
    product[0] = polynomial[0] * root;
    for k in 1..DEGREE + 1 {
        product[k] = polynomial[k - 1] + polynomial[k] * root;
    }
    product
}

/// The coefficients of A from that of Δ^(d − 1) down to that of Δ, and A(0). The
/// coefficient of z^(d − i) along the lines is that of Δ^i.
fn mask_polynomial(along: &[Gf128; DEGREE + 1], masks: &Masks) -> ([Gf128; DEGREE - 1], Gf128) {
    let mut polynomial = [Gf128::ZERO; DEGREE - 1];
    for i in 0..POLYNOMIAL_MASKS {
        let power = DEGREE - 1 - i;
        polynomial[i] = along[i + 1] + masks.slopes[power - 1];
        if power < POLYNOMIAL_MASKS {
            polynomial[i] += masks.intercepts[power];
        }
    }
    (polynomial, along[DEGREE] + masks.intercepts[0])
}
