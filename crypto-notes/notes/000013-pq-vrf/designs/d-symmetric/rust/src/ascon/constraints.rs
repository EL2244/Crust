//! The relation as polynomials over K in the witness.
//!
//! Rounds 1 and 12 are affine in the lifted key, so for each call to the permutation the states
//! after rounds 1, 6 and 11 are affine in the witness. Each gap of five rounds is closed by equating
//! three rounds forwards (degree 8) with two rounds backwards (degree 9).
//!
//! Branches and table indices here depend on the statement, and never on the witness.

use vrf_primitives::ascon::Lane;

use super::commitment::MatrixRow;
use super::function::{Key, LIFTED_KEY_BYTES, LiftedKey};
use super::state::{STATE_BITS, State, load_state};
use super::statement::{Statement, WitnessBits, input_point};
use super::wires::Wires;
use crate::primitives::field::Gf128;

/// The design's d.
pub const DEGREE: usize = 9;

/// The number of quadratic constraints.
pub const PRODUCT_CONSTRAINTS: usize = WitnessBits::LEN + 64;

/// A quadratic constraint, as the triple `(a, b, c)` of witness bits with `w[a]·w[b] = w[c]`.
///
/// They say that every entry is a bit, and that the third lane is `k1 AND k2`.
#[inline]
pub fn product_constraint(n: usize) -> (usize, usize, usize) {
    if n < WitnessBits::LEN {
        (n, n, n)
    } else {
        let j = n - WitnessBits::LEN;
        (j, 64 + j, 128 + j)
    }
}

/// The constraints of degree 9 for one statement.
pub struct RoundConstraints {
    value_start: KeyedLayer,
    value_end: KeyedLayer,
    commitment_start: KeyedLayer,
    commitment_end: MaskedState,
}

impl RoundConstraints {
    /// There are two calls, and each equates two pairs of states.
    pub const COUNT: usize = 4 * STATE_BITS;

    pub fn new(statement: &Statement) -> Self {
        let commitment = &statement.commitment;
        let mut value = load_state(&statement.value, 0);
        value.inverse_linear();
        Self {
            value_start: KeyedLayer::new(Layer::First, &input_point(commitment, statement.input)),
            value_end: KeyedLayer::new(Layer::Last, &value),
            commitment_start: KeyedLayer::new(Layer::First, &commitment.point()),
            commitment_end: MaskedState {
                masked: commitment.masked_state(),
                matrix: commitment.matrix(),
            },
        }
    }

    /// Evaluates a linear combination of the constraints at a point of K^ℓ, whose coordinates are
    /// in the order of [`Statement::witness`].
    pub fn evaluate(&self, weights: &[Gf128], point: &[Gf128]) -> Gf128 {
        let key = [
            Wires::load(point, 0, 64),
            Wires::load(point, 64, 64),
            Wires::load(point, 128, 64),
            Wires::load(point, 192 + 2 * STATE_BITS, 8),
        ];
        let value_call = weigh_call(
            &weights[..Self::COUNT / 2],
            self.value_start.at(&key),
            load_wires(point, 192),
            self.value_end.at(&key),
        );
        let commitment_call = weigh_call(
            &weights[Self::COUNT / 2..],
            self.commitment_start.at(&key),
            load_wires(point, 192 + STATE_BITS),
            self.commitment_end.at(&key),
        );
        value_call + commitment_call
    }
}

fn load_wires(point: &[Gf128], at: usize) -> State<Wires> {
    let mut lanes = [Wires([Gf128::ZERO; 64]); 5];
    for i in 0..5 {
        lanes[i] = Wires::load(point, at + 64 * i, 64);
    }
    State(lanes)
}

/// Combines the constraints of one call, given its states after the first S-box layer, after
/// round 6 and after round 11.
fn weigh_call(
    weights: &[Gf128],
    mut start: State<Wires>,
    middle: State<Wires>,
    end: State<Wires>,
) -> Gf128 {
    start.linear();
    let after_round_4 = start.forwards(1, 4).xor(&middle.backwards(4, 6));
    let after_round_9 = middle.forwards(6, 9).xor(&end.backwards(9, 11));
    weigh(&weights[..STATE_BITS], &after_round_4) + weigh(&weights[STATE_BITS..], &after_round_9)
}

fn weigh(weights: &[Gf128], state: &State<Wires>) -> Gf128 {
    let mut sum = Gf128::ZERO;
    for i in 0..5 {
        sum += Gf128::dot(&state.0[i].0, &weights[64 * i..64 * i + 64]);
    }
    sum
}

/// The two S-box layers that meet the key.
#[derive(Clone, Copy)]
enum Layer {
    /// Gives the state after the first S-box layer. That layer never multiplies lane 2 by lanes 0
    /// or 4, so `k3` needs no products.
    First,
    /// Gives the state after round 11, from the value with its last linear layer undone.
    Last,
}

impl Layer {
    fn apply(self, public: &State<u64>, k1: u64, k2: u64, k3: u8) -> State<u64> {
        let key = Key { k1, k2, k3 };
        match self {
            Self::First => {
                let mut state = public.xor(&key.input_mask());
                state.add_constant(0);
                state.sbox();
                state
            }
            Self::Last => {
                let mut state = public.xor(&key.output_mask());
                state.inverse_sbox();
                state.add_constant(11);
                state
            }
        }
    }
}

/// An S-box layer on a public state plus the key, written as an affine function of the lifted key.
struct KeyedLayer {
    constant: State<u64>,
    /// For each lane of the lifted key, the state bits to which its bit in that column is added.
    coefficients: LiftedKey<State<u64>>,
}

impl KeyedLayer {
    /// Reads off the algebraic normal form of the layer, in all 64 columns at once.
    fn new(layer: Layer, public: &State<u64>) -> Self {
        let constant = layer.apply(public, 0, 0, 0);
        let k1 = layer.apply(public, u64::MAX, 0, 0).xor(&constant);
        let k2 = layer.apply(public, 0, u64::MAX, 0).xor(&constant);
        let k3 = layer.apply(public, 0, 0, u8::MAX).xor(&constant);
        let both = layer.apply(public, u64::MAX, u64::MAX, 0).xor(&constant);
        Self {
            constant,
            coefficients: [k1, k2, both.xor(&k1).xor(&k2), k3],
        }
    }

    fn at(&self, key: &LiftedKey<Wires>) -> State<Wires> {
        let mut lanes = [Wires([Gf128::ZERO; 64]); 5];
        for i in 0..5 {
            lanes[i] = Wires::from_bits(self.constant.0[i]);
            for n in 0..4 {
                lanes[i].add_selected(&key[n], self.coefficients[n].0[i]);
            }
        }
        State(lanes)
    }
}

/// The state after round 11 of the public key's call, `z = p + M·w`.
struct MaskedState {
    masked: State<u64>,
    matrix: Vec<MatrixRow>,
}

const NIBBLES: usize = 2 * LIFTED_KEY_BYTES;

impl MaskedState {
    /// Multiplies by the matrix four columns at a time, with a table for each four.
    fn at(&self, key: &LiftedKey<Wires>) -> State<Wires> {
        let mut tables = [[Gf128::ZERO; 16]; NIBBLES];
        for n in 0..NIBBLES {
            tables[n] = subset_sums(&key[n / 16], 4 * (n % 16));
        }
        let mut lanes = [Wires([Gf128::ZERO; 64]); 5];
        for i in 0..5 {
            lanes[i] = Wires::from_bits(self.masked.0[i]);
            for j in 0..64 {
                lanes[i].0[j] += row_sum(&tables, &self.matrix[64 * i + j]);
            }
        }
        State(lanes)
    }
}

/// Entry `s` is the sum of those of the four wires from place `at` that the bits of `s` select.
#[inline]
fn subset_sums(wires: &Wires, at: usize) -> [Gf128; 16] {
    let mut table = [Gf128::ZERO; 16];
    for t in 0..4 {
        for subset in 0..1 << t {
            table[(1 << t) + subset] = table[subset] + wires.0[at + t];
        }
    }
    table
}

#[inline]
fn row_sum(tables: &[[Gf128; 16]; NIBBLES], row: &MatrixRow) -> Gf128 {
    let mut sum = Gf128::ZERO;
    for n in 0..NIBBLES {
        sum += tables[n][((row[n / 16] >> (4 * (n % 16))) % 16) as usize];
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascon::KeyCommitment;
    use crate::oracle::{aes256, keystream};

    #[test]
    fn hold_for_the_witness_and_fail_with_any_bit_flipped() {
        let key = Key::from_bytes(b"seventeen bytes!!");
        let statement = Statement::evaluate(KeyCommitment::new(&[1; 16], key), b"input", key);
        let (constraints, witness) = (RoundConstraints::new(&statement), statement.witness(key));
        let weights = keystream(&aes256(&[2; 32]), 0, RoundConstraints::COUNT);
        let weights: Vec<_> = weights.into_iter().map(Gf128).collect();

        let holds = |flipped: Option<usize>| {
            let point: Vec<_> = (0..WitnessBits::LEN)
                .map(|i| (witness.bit(i) ^ (flipped == Some(i))).into())
                .collect();
            constraints.evaluate(&weights, &point).bits() == 0
        };
        assert!(holds(None));
        assert!((0..WitnessBits::LEN).all(|i| !holds(Some(i))));
    }
}
