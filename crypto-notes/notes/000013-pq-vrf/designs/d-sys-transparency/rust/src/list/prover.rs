//! The sumcheck's prover, which follows `prover.c`.
//!
//! After step 1 a layer's claim is `c = Σ_i eq(r, i)·f(i)`, where `f = Σ_g w_g·a_g·b_g + Λ`. Nearly
//! all the work is in step 2. Its first six rounds run on bits, and the tables that then move into
//! the field are 64 times shorter than the list.
//!
//! The key, the trace and the messages are secret. The circuit, rows, weights and challenges are
//! public, and only they decide a branch or an address.

use super::bitslice::{BLOCK_ROWS, Combination, Planes, Tables};
use super::circuit::{Circuit, KEY};
use super::multilinear::{eq_table, fold, variables};
use super::rows::{CHUNK_BLOCKS, CHUNK_VARIABLES, MIN_LOG_ROWS, Rows};
use super::trace::Trace;
use super::weights;
use crate::arch::Block;
use crate::bits::Bit;
use crate::field::{Gf128, Unreduced, dot};
use crate::vole::Sender;

/// The size 3^6 of the grid {0, 1, ∞}^6, whose values determine a polynomial of degree 2 in each of
/// six variables. The value at ∞ is the coefficient of the square. A point is numbered in base 3,
/// with the first variable lowest and 2 for ∞.
const GRID: usize = 729;

/// Sends the sumcheck's messages. `trace` must have been made for `circuit`.
pub fn prove(
    circuit: &Circuit,
    trace: &mut Trace,
    rows: &Rows,
    key: &[u64],
    verifier: &mut Sender,
) {
    trace.evaluate(rows, key, circuit.key_bits);
    let mut key_elements = Vec::with_capacity(circuit.key_bits);
    for i in 0..circuit.key_bits {
        key_elements.push(Gf128::from_bit(Bit::of(key, i)));
    }
    let mut claim = Claim {
        point: challenges(verifier, rows.log_len()),
        value: Gf128::zero(),
    };
    let mut weights = weights::on_outputs(circuit, &challenges(verifier, circuit.outputs.len()));
    let mut folded = Folded {
        operands: Vec::new(),
        linear: Vec::new(),
    };

    for i in 1..circuit.layers.len() {
        // Step 1.
        let depth = circuit.layers.len() - i;
        let gate_weights = weights::take_layer(circuit, depth, &mut weights);
        let key_part = weights::key_part(circuit, &weights, &key_elements);
        let linear = linear_part(circuit, trace, rows.blocks(), &weights, key_part);
        let summand = Summand::new(circuit, depth, trace, gate_weights, linear);

        // Step 2: the row variables.
        let grid = summand.on_grid(trace, &claim.point);
        grid_rounds(grid, &mut claim, verifier);
        summand.fold_chunks(trace, &claim.point, &mut folded);
        field_rounds(&summand, &mut folded, &mut claim, verifier);

        // Steps 3 and 4: the inner product over the gates.
        let (left, right) = summand.factors(&folded);
        let product = dot(&left, &right);
        verifier.send_one(product);
        let (gate_point, a, b) = inner_product_rounds(left, right, verifier);

        // Step 5: the next claim.
        let lambda = verifier.send_two(a, b);
        let mu = verifier.challenge();
        let sum = product.add(lambda.mul(a)).add(mu.mul(b));
        claim.value = claim.value.add(sum);
        weights::add_operands(
            circuit,
            depth,
            &mut weights,
            &summand.gate_weights,
            &gate_point,
            lambda,
            mu,
        );
    }
}

fn challenges(verifier: &mut Sender, count: usize) -> Vec<Gf128> {
    let mut challenges = Vec::with_capacity(count);
    for _ in 0..count {
        challenges.push(verifier.challenge());
    }
    challenges
}

/// The point r and the value c of the running claim.
struct Claim {
    point: Vec<Gf128>,
    value: Gf128,
}

impl Claim {
    /// One round of step 2, which returns its challenge. The claim itself gives c1, unless the
    /// coordinate is zero. Only then is the value at 1 read.
    fn round(&mut self, variable: usize, values: [Gf128; 3], verifier: &mut Sender) -> Gf128 {
        let [c0, at_one, c2] = values;
        let coordinate = self.point[variable];
        let c1 = if coordinate.is_zero() {
            c0.add(at_one).add(c2)
        } else {
            self.value.add(c0).mul(coordinate.invert()).add(c2)
        };
        let t = verifier.send_two(c1, c2);
        self.point[variable] = t;
        self.value = c0.add(t.mul(c1.add(t.mul(c2))));
        t
    }
}

/// Λ on each block of rows.
fn linear_part(
    circuit: &Circuit,
    trace: &Trace,
    blocks: usize,
    weights: &[Gf128],
    key_part: Gf128,
) -> Vec<[Gf128; BLOCK_ROWS]> {
    let (mut columns, mut column_weights) = (Vec::new(), Vec::new());
    for wire in 0..circuit.nodes.len() {
        if !weights[wire].is_zero() && circuit.nodes[wire].kind != KEY {
            columns.push(trace.column(wire as u32));
            column_weights.push(weights[wire]);
        }
    }
    let combination = Combination::new(&column_weights);
    let mut tables = Tables::new();
    let mut values = Vec::with_capacity(columns.len());
    let mut linear = Vec::with_capacity(blocks);
    for block in 0..blocks {
        values.clear();
        trace.read(block, &columns, &mut values);
        let mut sums = combination.evaluate(&mut tables, &values);
        for i in 0..BLOCK_ROWS {
            sums[i] = sums[i].add(key_part);
        }
        linear.push(sums);
    }
    linear
}

/// One layer's `f = Σ_g w_g·a_g·b_g + Λ`, in terms of the trace.
struct Summand {
    /// The columns of the distinct operands of the AND gates.
    operands: Vec<usize>,
    /// The positions of a_g and b_g in `operands`.
    gate_operands: Vec<[usize; 2]>,
    gate_weights: Vec<Gf128>,
    /// Λ on each block of rows.
    linear: Vec<[Gf128; BLOCK_ROWS]>,
}

/// The tables of the operands and of Λ over the variables that remain. Every layer reuses them.
struct Folded {
    operands: Vec<Vec<Gf128>>,
    linear: Vec<Gf128>,
}

impl Summand {
    fn new(
        circuit: &Circuit,
        depth: usize,
        trace: &Trace,
        gate_weights: Vec<Gf128>,
        linear: Vec<[Gf128; BLOCK_ROWS]>,
    ) -> Self {
        let ands = &circuit.layers[depth].ands;
        let mut used = vec![false; circuit.nodes.len()];
        for i in 0..ands.len() {
            let node = circuit.nodes[ands[i] as usize];
            used[node.left as usize] = true;
            used[node.right as usize] = true;
        }
        let mut operands = Vec::new();
        let mut position = Vec::with_capacity(used.len());
        for wire in 0..used.len() {
            position.push(operands.len());
            if used[wire] {
                operands.push(trace.column(wire as u32));
            }
        }
        let mut gate_operands = Vec::with_capacity(ands.len());
        for i in 0..ands.len() {
            let node = circuit.nodes[ands[i] as usize];
            gate_operands.push([position[node.left as usize], position[node.right as usize]]);
        }
        Self {
            operands,
            gate_operands,
            gate_weights,
            linear,
        }
    }

    /// f on the grid in its first six variables, and summed against `eq` in the others.
    fn on_grid(&self, trace: &Trace, point: &[Gf128]) -> Vec<Gf128> {
        let eq_row = eq_table(&point[CHUNK_VARIABLES..MIN_LOG_ROWS]);
        let eq_chunk = eq_table(&point[MIN_LOG_ROWS..]);
        let mut sums = vec![Planes::zero(); GRID];
        let mut corners = Vec::new();
        let mut spare = vec![Block::splat(0); CHUNK_BLOCKS * self.operands.len()];
        let mut tables = Tables::new();
        let mut outputs = vec![Block::splat(0); self.gate_weights.len()];
        for chunk in 0..eq_chunk.len() {
            corners.clear();
            for block in 0..CHUNK_BLOCKS {
                trace.read(chunk * CHUNK_BLOCKS + block, &self.operands, &mut corners);
            }
            let mut weights = Vec::with_capacity(self.gate_weights.len());
            for i in 0..self.gate_weights.len() {
                weights.push(self.gate_weights[i].mul(eq_chunk[chunk]));
            }
            let weights = Combination::new(&weights);
            self.products(
                &weights,
                &mut tables,
                &mut outputs,
                &corners,
                &mut spare,
                &mut sums,
            );
        }

        let mut grid = Vec::with_capacity(GRID);
        for i in 0..GRID {
            grid.push(dot(&sums[i].into_elements(), &eq_row));
        }
        // Λ has degree 1, so it vanishes at every point with a coordinate ∞.
        for block in 0..self.linear.len() {
            let index = grid_index(block % CHUNK_BLOCKS);
            let term = dot(&self.linear[block], &eq_row);
            grid[index] = grid[index].add(eq_chunk[block / CHUNK_BLOCKS].mul(term));
        }
        grid
    }

    /// Sums `w_g·a_g·b_g` at every point of the grid, for one chunk: given all operands at each of
    /// 2^k corners, adds to the sums at 3^k points. The operands are still bits there, because a
    /// multilinear polynomial at ∞ is the XOR of its values at 0 and 1.
    fn products(
        &self,
        weights: &Combination,
        tables: &mut Tables,
        outputs: &mut [Block],
        corners: &[Block],
        spare: &mut [Block],
        sums: &mut [Planes],
    ) {
        if sums.len() == 1 {
            self.multiply(corners, outputs);
            weights.accumulate(tables, outputs, &mut sums[0]);
        } else {
            let (half, third) = (corners.len() / 2, sums.len() / 3);
            let (at_zero, at_one) = (&corners[..half], &corners[half..]);
            let (at_infinity, spare) = spare.split_at_mut(half);
            slopes(at_zero, at_one, at_infinity);
            let (zero, one, infinity) = (0..third, third..2 * third, 2 * third..3 * third);
            self.products(weights, tables, outputs, at_zero, spare, &mut sums[zero]);
            self.products(weights, tables, outputs, at_one, spare, &mut sums[one]);
            self.products(
                weights,
                tables,
                outputs,
                at_infinity,
                spare,
                &mut sums[infinity],
            );
        }
    }

    #[inline]
    fn multiply(&self, operands: &[Block], outputs: &mut [Block]) {
        for i in 0..outputs.len() {
            let [a, b] = self.gate_operands[i];
            outputs[i] = operands[a].and(operands[b]);
        }
    }

    /// Fixes the first six variables, which turns each chunk of bits into a block of field elements.
    fn fold_chunks(&self, trace: &Trace, point: &[Gf128], folded: &mut Folded) {
        let eq = eq_table(&point[..CHUNK_VARIABLES]);
        let combination = Combination::new(&eq);
        let mut tables = Tables::new();
        let count = self.operands.len();
        // The extra block stops the rows of this matrix from falling into the same cache sets.
        let mut by_operand = vec![[Block::splat(0); CHUNK_BLOCKS + 1]; count];
        let mut values = Vec::with_capacity(count);
        folded.linear.clear();
        folded.operands.resize(count, Vec::new());
        for i in 0..count {
            folded.operands[i].clear();
        }

        for chunk in 0..self.linear.len() / CHUNK_BLOCKS {
            for block in 0..CHUNK_BLOCKS {
                values.clear();
                trace.read(chunk * CHUNK_BLOCKS + block, &self.operands, &mut values);
                for i in 0..count {
                    by_operand[i][block] = values[i];
                }
            }
            for i in 0..count {
                let sums = combination.evaluate(&mut tables, &by_operand[i][..CHUNK_BLOCKS]);
                folded.operands[i].extend_from_slice(&sums);
            }
            self.fold_linear(chunk, &eq, &mut folded.linear);
        }
    }

    fn fold_linear(&self, chunk: usize, eq: &[Gf128], out: &mut Vec<Gf128>) {
        let mut sums = [Unreduced::zero(); BLOCK_ROWS];
        for block in 0..CHUNK_BLOCKS {
            let values = &self.linear[chunk * CHUNK_BLOCKS + block];
            for i in 0..BLOCK_ROWS {
                sums[i].add_product(eq[block], values[i]);
            }
        }
        for i in 0..BLOCK_ROWS {
            out.push(sums[i].reduce());
        }
    }

    /// The vectors of w_g·a_g and of b_g, once every variable is fixed.
    fn factors(&self, folded: &Folded) -> (Vec<Gf128>, Vec<Gf128>) {
        let (mut left, mut right) = (Vec::new(), Vec::new());
        for i in 0..self.gate_weights.len() {
            let [a, b] = self.gate_operands[i];
            left.push(self.gate_weights[i].mul(folded.operands[a][0]));
            right.push(folded.operands[b][0]);
        }
        (left, right)
    }
}

#[inline]
fn slopes(at_zero: &[Block], at_one: &[Block], out: &mut [Block]) {
    let (at_zero, at_one) = (&at_zero[..out.len()], &at_one[..out.len()]);
    for i in 0..out.len() {
        out[i] = at_zero[i].xor(at_one[i]);
    }
}

/// The position in the grid of a corner of the Boolean cube.
fn grid_index(corner: usize) -> usize {
    let mut index = 0;
    for i in 0..CHUNK_VARIABLES {
        index = 3 * index + ((corner >> (CHUNK_VARIABLES - 1 - i)) & 1);
    }
    index
}

/// The first six rounds of step 2.
fn grid_rounds(mut grid: Vec<Gf128>, claim: &mut Claim, verifier: &mut Sender) {
    for variable in 0..CHUNK_VARIABLES {
        let eq = eq_table(&claim.point[variable + 1..CHUNK_VARIABLES]);
        let (mut c0, mut at_one, mut c2) = (Gf128::zero(), Gf128::zero(), Gf128::zero());
        for corner in 0..eq.len() {
            let line = 3 * grid_index(corner);
            c0 = c0.add(eq[corner].mul(grid[line]));
            at_one = at_one.add(eq[corner].mul(grid[line + 1]));
            c2 = c2.add(eq[corner].mul(grid[line + 2]));
        }
        let t = claim.round(variable, [c0, at_one, c2], verifier);
        grid = fold_grid(&grid, t);
    }
}

fn fold_grid(grid: &[Gf128], t: Gf128) -> Vec<Gf128> {
    let mut out = Vec::with_capacity(grid.len() / 3);
    for i in 0..grid.len() / 3 {
        let (zero, one, infinity) = (grid[3 * i], grid[3 * i + 1], grid[3 * i + 2]);
        let slope = zero.add(one).add(infinity).add(t.mul(infinity));
        out.push(zero.add(t.mul(slope)));
    }
    out
}

/// The product of two tables at 0 and at ∞ in the first variable, summed against `eq`.
#[inline]
fn product_ends(a: &[Gf128], b: &[Gf128], eq: &[Gf128]) -> (Gf128, Gf128) {
    let (a, b) = (&a[..2 * eq.len()], &b[..2 * eq.len()]);
    let (mut at_zero, mut at_infinity) = (Unreduced::zero(), Unreduced::zero());
    for i in 0..eq.len() {
        let (a0, a1, b0, b1) = (a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1]);
        at_zero.add_product(eq[i], a0.mul(b0));
        at_infinity.add_product(eq[i], a0.add(a1).mul(b0.add(b1)));
    }
    (at_zero.reduce(), at_infinity.reduce())
}

/// f at 1 in the first variable, summed against `eq`.
#[cold]
fn value_at_one(summand: &Summand, folded: &Folded, eq: &[Gf128]) -> Gf128 {
    let mut sum = Gf128::zero();
    for i in 0..eq.len() {
        let mut value = folded.linear[2 * i + 1];
        for gate in 0..summand.gate_weights.len() {
            let [a, b] = summand.gate_operands[gate];
            let product = folded.operands[a][2 * i + 1].mul(folded.operands[b][2 * i + 1]);
            value = value.add(summand.gate_weights[gate].mul(product));
        }
        sum = sum.add(eq[i].mul(value));
    }
    sum
}

/// The remaining rounds of step 2.
fn field_rounds(summand: &Summand, folded: &mut Folded, claim: &mut Claim, verifier: &mut Sender) {
    for variable in CHUNK_VARIABLES..claim.point.len() {
        let eq = eq_table(&claim.point[variable + 1..]);
        let (mut c0, mut c2) = (Gf128::zero(), Gf128::zero());
        for i in 0..eq.len() {
            c0 = c0.add(eq[i].mul(folded.linear[2 * i]));
        }
        for i in 0..summand.gate_weights.len() {
            let [a, b] = summand.gate_operands[i];
            let (zero, infinity) = product_ends(&folded.operands[a], &folded.operands[b], &eq);
            c0 = c0.add(summand.gate_weights[i].mul(zero));
            c2 = c2.add(summand.gate_weights[i].mul(infinity));
        }
        let at_one = if claim.point[variable].is_zero() {
            value_at_one(summand, folded, &eq)
        } else {
            Gf128::zero()
        };
        let t = claim.round(variable, [c0, at_one, c2], verifier);
        fold(&mut folded.linear, t);
        for i in 0..folded.operands.len() {
            fold(&mut folded.operands[i], t);
        }
    }
}

/// Step 4. Returns the point s, and both vectors' extensions there.
fn inner_product_rounds(
    mut left: Vec<Gf128>,
    mut right: Vec<Gf128>,
    verifier: &mut Sender,
) -> (Vec<Gf128>, Gf128, Gf128) {
    let count = variables(left.len());
    left.resize(1 << count, Gf128::zero());
    right.resize(1 << count, Gf128::zero());
    let mut point = Vec::with_capacity(count);
    for _ in 0..count {
        let (mut c0, mut c2) = (Gf128::zero(), Gf128::zero());
        for i in 0..left.len() / 2 {
            let (a0, a1) = (left[2 * i], left[2 * i + 1]);
            let (b0, b1) = (right[2 * i], right[2 * i + 1]);
            c0 = c0.add(a0.mul(b0));
            c2 = c2.add(a0.add(a1).mul(b0.add(b1)));
        }
        let t = verifier.send_two(c0, c2);
        fold(&mut left, t);
        fold(&mut right, t);
        point.push(t);
    }
    (point, left[0], right[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A zero coordinate comes with chance 2^-128, so no whole proof reaches these two paths.
    #[test]
    fn a_zero_coordinate_takes_the_value_at_one() {
        let [c0, c1, c2] = [3, 5, 9].map(Gf128::new);
        let mut claim = Claim {
            point: vec![Gf128::zero()],
            value: c0,
        };
        let mut sender = Sender::new([0; 32], vec![Gf128::zero(); 2]);
        claim.round(0, [c0, c0.add(c1).add(c2), c2], &mut sender);
        assert_eq!(sender.sent, [c1, c2]);

        let elements = |numbers: [u128; 2]| numbers.map(Gf128::new).to_vec();
        let summand = Summand {
            operands: Vec::new(),
            gate_operands: vec![[0, 1]],
            gate_weights: vec![Gf128::new(2)],
            linear: Vec::new(),
        };
        let mut folded = Folded {
            operands: vec![elements([64, 4]), elements([128, 2])],
            linear: elements([32, 1]),
        };
        let value = value_at_one(&summand, &folded, &[Gf128::new(2)]);
        assert_eq!(value, Gf128::new(34));

        claim.point = vec![Gf128::zero(); CHUNK_VARIABLES + 1];
        let mut sender = Sender::new([0; 32], vec![Gf128::zero(); 2]);
        field_rounds(&summand, &mut folded, &mut claim, &mut sender);
        let [c0, at_one, c2] = [0x4020, 17, 0x4510].map(Gf128::new);
        assert_eq!(sender.sent, [c0.add(at_one).add(c2), c2]);
    }
}
