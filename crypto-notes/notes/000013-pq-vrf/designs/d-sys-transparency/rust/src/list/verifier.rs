//! The sumcheck's verifier, as constraints of degree at most 2.

use super::multilinear::variables;
use super::{Circuit, Rows, weights};
use crate::field::Gf128;
use crate::vole::{Receiver, Ring};

/// Appends the values that the verifier requires to be zero: `A·B + p′` for each layer, and then
/// the error of the last claim.
pub fn constraints<R: Ring>(
    circuit: &Circuit,
    rows: &Rows,
    key: &[R],
    prover: &mut Receiver<R>,
    out: &mut Vec<R>,
) {
    let mut point = challenges(prover, rows.log_len());
    let mut weights = weights::on_outputs(circuit, &challenges(prover, circuit.outputs.len()));
    let mut claim = R::constant(Gf128::zero());

    for i in 1..circuit.layers.len() {
        let depth = circuit.layers.len() - i;
        let gate_weights = weights::take_layer(circuit, depth, &mut weights);

        // Step 2: the row variables.
        claim = row_rounds(prover, &mut point, claim);

        // Steps 3 and 4: the inner product over the gates.
        let (product, _) = prover.receive_one();
        claim = claim.plus(product);
        let (gate_point, last) = gate_rounds(prover, variables(gate_weights.len()), product);

        // Step 5: the next claim.
        let (a, b, lambda) = prover.receive_two();
        let mu = prover.challenge();
        out.push(a.times(b).plus(last));
        claim = claim.plus(a.scale(lambda)).plus(b.scale(mu));
        weights::add_operands(
            circuit,
            depth,
            &mut weights,
            &gate_weights,
            &gate_point,
            lambda,
            mu,
        );
    }

    weights::take_layer(circuit, 0, &mut weights);
    let row_part = rows.evaluate(&weights[..circuit.row_bits], &point);
    let key_part = weights::key_part(circuit, &weights, key);
    out.push(claim.plus(R::constant(row_part)).plus(key_part));
}

fn challenges<R: Ring>(prover: &mut Receiver<R>, count: usize) -> Vec<Gf128> {
    let mut challenges = Vec::with_capacity(count);
    for _ in 0..count {
        challenges.push(prover.challenge());
    }
    challenges
}

fn row_rounds<R: Ring>(prover: &mut Receiver<R>, point: &mut [Gf128], mut claim: R) -> R {
    for i in 0..point.len() {
        let (c1, c2, t) = prover.receive_two();
        let c0 = claim.plus(c1.plus(c2).scale(point[i]));
        claim = c0.plus(c1.plus(c2.scale(t)).scale(t));
        point[i] = t;
    }
    claim
}

fn gate_rounds<R: Ring>(prover: &mut Receiver<R>, count: usize, mut product: R) -> (Vec<Gf128>, R) {
    let mut point = Vec::with_capacity(count);
    for _ in 0..count {
        let (c0, c2, t) = prover.receive_two();
        let c1 = product.plus(c2);
        product = c0.plus(c1.plus(c2.scale(t)).scale(t));
        point.push(t);
    }
    (point, product)
}
