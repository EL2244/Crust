//! The weights w of a claim, one for each wire. They are public, and both parties update them in
//! the same way.

use super::circuit::Circuit;
use super::multilinear::eq_table;
use crate::field::Gf128;
use crate::vole::Ring;

/// The first claim's weights, from one challenge for each output.
pub fn on_outputs(circuit: &Circuit, challenges: &[Gf128]) -> Vec<Gf128> {
    let mut weights = vec![Gf128::zero(); circuit.nodes.len()];
    for i in 0..circuit.outputs.len() {
        add(&mut weights, circuit.outputs[i], challenges[i]);
    }
    weights
}

#[inline]
fn add(weights: &mut [Gf128], wire: u32, weight: Gf128) {
    weights[wire as usize] = weights[wire as usize].add(weight);
}

#[inline]
fn take(weights: &mut [Gf128], wire: u32) -> Gf128 {
    let weight = weights[wire as usize];
    weights[wire as usize] = Gf128::zero();
    weight
}

/// Step 1. Passes the weights of a layer's XOR gates to their operands, and takes out those of
/// its AND gates. What remains is the weighted sum Λ of shallower wires.
pub fn take_layer(circuit: &Circuit, depth: usize, weights: &mut [Gf128]) -> Vec<Gf128> {
    let layer = &circuit.layers[depth];
    for i in 0..layer.xors.len() {
        let wire = layer.xors[layer.xors.len() - 1 - i];
        let node = circuit.nodes[wire as usize];
        let weight = take(weights, wire);
        add(weights, node.left, weight);
        add(weights, node.right, weight);
    }
    let mut gate_weights = Vec::with_capacity(layer.ands.len());
    for i in 0..layer.ands.len() {
        gate_weights.push(take(weights, layer.ands[i]));
    }
    gate_weights
}

/// Step 5. Adds λ times the claim about left operands, and μ times that about right operands.
pub fn add_operands(
    circuit: &Circuit,
    depth: usize,
    weights: &mut [Gf128],
    gate_weights: &[Gf128],
    gate_point: &[Gf128],
    lambda: Gf128,
    mu: Gf128,
) {
    let ands = &circuit.layers[depth].ands;
    let eq = eq_table(gate_point);
    for i in 0..ands.len() {
        let node = circuit.nodes[ands[i] as usize];
        add(weights, node.left, lambda.mul(eq[i]).mul(gate_weights[i]));
        add(weights, node.right, mu.mul(eq[i]));
    }
}

/// The part of the claim that falls on the key and the constant 1. It is the same on every row.
pub fn key_part<R: Ring>(circuit: &Circuit, weights: &[Gf128], key: &[R]) -> R {
    let mut sum = R::constant(weights[circuit.row_bits + circuit.key_bits]);
    for i in 0..circuit.key_bits {
        sum = sum.plus(key[i].scale(weights[circuit.row_bits + i]));
    }
    sum
}
