//! The witness and the constraints of the design's section 3.
//!
//! They say that some key k has F(k, H("input", x)) = v and F(k, H("key")) = T(s).
//! The witness has these parts, in order.
//!
//! | Bits | Part                                        |
//! |-----:|---------------------------------------------|
//! |  160 | k1, k2 and k3                               |
//! |   64 | k1 AND k2                                   |
//! |  320 | the state after round 6 of the input's call |
//! |  320 | the state after round 6 of the key's call   |
//! |  320 | the state after round 11 of the key's call  |
//! |   11 | the selector s                              |
//!
//! The states after round 1 of both calls, and after round 11 of the input's,
//! are affine in the first two parts. Each gap of five rounds is checked three
//! forwards (degree 8) against two backwards (degree 9).

use vrf_primitives::ascon::{Lane, State};
use vrf_primitives::secret::erase;

use crate::function::Key;
use crate::params::{Digest, Lanes, SELECTOR_BITS, WITNESS_BITS, WITNESS_WORDS};
use crate::primitives::bits::Bits;
use crate::primitives::field::{Gf128, dot, mul_each};
use crate::ring::{self, ONE_HOT_CONSTRAINTS, PACKED_KEY_LEN};
use crate::{Statement, oracle};

const STATE_BITS: usize = 320;

// The bits at which the parts of the witness begin.
const K2: usize = 64;
const K3: usize = 128;
const K1_AND_K2: usize = 160;
const INPUT_6: usize = 224;
const KEY_6: usize = 544;
const KEY_11: usize = 864;
const SELECTOR: usize = 1184;

// The challenge χ has a weight for each constraint. They are drawn in this order,
// after those for k1 AND k2.
const GAPS: usize = 64;
const ONE_HOT: usize = 1344;
const PACKED_KEY: usize = 1346;
const BOOLEAN: usize = 1349;

/// The number of constraints.
pub const CONSTRAINTS: usize = 2544;

/// A string as long as the witness.
pub type WitnessBits = Bits<WITNESS_WORDS>;

/// The string w to which the prover commits. It is erased when it is dropped.
pub struct Witness(pub WitnessBits);

impl Witness {
    pub fn new(key: &Key, input: &[u8], selector: u64) -> Self {
        let input_6 = key.start(&State(oracle::input_point(input))).forwards(0, 6);
        let key_6 = key.start(&State(oracle::key_point())).forwards(0, 6);
        let key_11 = key_6.forwards(6, 11);

        let mut bits = Bits::zero();
        bits.put(0, 64, key.k1);
        bits.put(K2, 64, key.k2);
        bits.put(K3, 32, key.k3);
        bits.put(K1_AND_K2, 64, key.k1 & key.k2);
        put_state(&mut bits, INPUT_6, &input_6);
        put_state(&mut bits, KEY_6, &key_6);
        put_state(&mut bits, KEY_11, &key_11);
        bits.put(SELECTOR, SELECTOR_BITS, selector);
        Self(bits)
    }

    fn erase(&mut self) {
        erase(&mut self.0.0);
    }
}

fn put_state(bits: &mut WitnessBits, start: usize, state: &State<u64>) {
    for i in 0..5 {
        bits.put(start + 64 * i, 64, state.0[i]);
    }
}

impl Drop for Witness {
    fn drop(&mut self) {
        self.erase();
    }
}

/// A random combination of all the constraints, as one polynomial over K.
pub struct Constraints {
    /// Round 1 of the input's call, before its linear layer.
    input_1: AffineState,
    /// The state after round 11 of the input's call, before its last constant is taken off.
    input_11: AffineState,
    /// Round 1 of the key's call, before its linear layer.
    key_1: AffineState,
    weights: Vec<Gf128>,
    /// What the weights of the packed key amount to on each bit of a public key.
    public_key_weights: [Gf128; STATE_BITS],
    table: Vec<Gf128>,
}

impl Constraints {
    /// Draws the combination from the digest of the second message.
    pub fn new(statement: &Statement<'_>, value: &Lanes, h2: &Digest) -> Self {
        let weights = oracle::constraint_weights(statement.suite, h2);
        let packed_key = &weights[PACKED_KEY..PACKED_KEY + PACKED_KEY_LEN];
        Self {
            input_1: AffineState::first(&oracle::input_point(statement.input)),
            input_11: AffineState::last(value),
            key_1: AffineState::first(&oracle::key_point()),
            public_key_weights: weights_of_bits(packed_key),
            table: statement.ring.table(packed_key),
            weights,
        }
    }

    /// Evaluates the polynomial, which vanishes at a valid witness. The point
    /// has an element of K for each bit of the witness.
    pub fn evaluate(&self, point: &[Gf128]) -> Gf128 {
        let weights = &self.weights;
        let key = Key {
            k1: WireLane::read(point, 0, 64),
            k2: WireLane::read(point, K2, 64),
            k3: WireLane::read(point, K3, 32),
        };
        let k1_and_k2 = WireLane::read(point, K1_AND_K2, 64);
        let input_6 = read_state(point, INPUT_6);
        let key_6 = read_state(point, KEY_6);
        let key_11 = read_state(point, KEY_11);
        let selector = &point[SELECTOR..SELECTOR + SELECTOR_BITS];

        let product = k1_and_k2.xor(&key.k1.and(&key.k2));
        let mut sum = dot(&weights[..GAPS], &product.0);

        let mut input_1 = self.input_1.evaluate(&key, &k1_and_k2);
        input_1.linear();
        let mut input_11 = self.input_11.evaluate(&key, &k1_and_k2);
        input_11.add_constant(11);
        let mut key_1 = self.key_1.evaluate(&key, &k1_and_k2);
        key_1.linear();
        sum += weigh(weights, GAPS, &gap(&input_1, 1, &input_6));
        sum += weigh(weights, GAPS + STATE_BITS, &gap(&input_6, 6, &input_11));
        sum += weigh(weights, GAPS + 2 * STATE_BITS, &gap(&key_1, 1, &key_6));
        sum += weigh(weights, GAPS + 3 * STATE_BITS, &gap(&key_6, 6, &key_11));

        let one_hot = &weights[ONE_HOT..ONE_HOT + ONE_HOT_CONSTRAINTS];
        sum += dot(one_hot, &ring::one_hot(selector));

        sum += weigh(&self.public_key_weights, 0, &key.finish(key_11, 11));
        sum += ring::look_up(selector, &self.table);

        for i in 0..WITNESS_BITS {
            sum += weights[BOOLEAN + i] * (point[i] * point[i] + point[i]);
        }
        sum
    }
}

/// What the weights of a packed state amount to on each of its bits.
fn weights_of_bits(packed: &[Gf128]) -> [Gf128; STATE_BITS] {
    let mut weights = [Gf128::ZERO; STATE_BITS];
    for i in 0..STATE_BITS {
        weights[i] = packed[i / 128] * Gf128(1 << (i % 128));
    }
    weights
}

fn read_state(point: &[Gf128], start: usize) -> State<WireLane> {
    State([
        WireLane::read(point, start, 64),
        WireLane::read(point, start + 64, 64),
        WireLane::read(point, start + 128, 64),
        WireLane::read(point, start + 192, 64),
        WireLane::read(point, start + 256, 64),
    ])
}

/// Three rounds forwards from the state after `start` rounds, against two
/// backwards from the state five rounds later.
fn gap(first: &State<WireLane>, start: usize, last: &State<WireLane>) -> State<WireLane> {
    let forwards = first.forwards(start, start + 3);
    forwards.xor(&last.backwards(start + 3, start + 5))
}

/// The sum of the state's elements, times the weights from `start` on.
fn weigh(weights: &[Gf128], start: usize, state: &State<WireLane>) -> Gf128 {
    let mut sum = Gf128::ZERO;
    for i in 0..5 {
        sum += dot(&weights[start + 64 * i..start + 64 * i + 64], &state.0[i].0);
    }
    sum
}

/// The result of one S-box layer, or its inverse, on a public state plus the key.
///
/// Each bit depends only on the key's three bits in the same column, and k3 is
/// never multiplied by the other two. So it is affine in k1, k2, k3 and k1 AND k2.
struct AffineState {
    constant: State<u64>,
    k1: State<u64>,
    k2: State<u64>,
    k3: State<u64>,
    k1_and_k2: State<u64>,
}

impl AffineState {
    /// The S-box layer of round 1, from a point.
    fn first(point: &Lanes) -> Self {
        let mut public = State(*point);
        public.add_constant(0);
        Self::of(false, &public)
    }

    /// The inverse S-box layer of round 12, from a value.
    fn last(value: &Lanes) -> Self {
        let mut public = State(*value);
        public.inverse_linear();
        Self::of(true, &public)
    }

    /// Interpolates all columns of the layer at once.
    fn of(inverse: bool, public: &State<u64>) -> Self {
        let constant = layer(inverse, public, 0, 0, 0);
        let at_k1 = layer(inverse, public, !0, 0, 0);
        let at_k2 = layer(inverse, public, 0, !0, 0);
        let at_k3 = layer(inverse, public, 0, 0, !0);
        let at_both = layer(inverse, public, !0, !0, 0);
        Self {
            constant,
            k1: constant.xor(&at_k1),
            k2: constant.xor(&at_k2),
            k3: constant.xor(&at_k3),
            k1_and_k2: constant.xor(&at_k1).xor(&at_k2).xor(&at_both),
        }
    }

    fn evaluate(&self, key: &Key<WireLane>, k1_and_k2: &WireLane) -> State<WireLane> {
        let mut state = State([WireLane::from_bits(0); 5]);
        for i in 0..5 {
            state.0[i] = WireLane::from_bits(self.constant.0[i])
                .xor(&key.k1.select(self.k1.0[i]))
                .xor(&key.k2.select(self.k2.0[i]))
                .xor(&key.k3.select(self.k3.0[i]))
                .xor(&k1_and_k2.select(self.k1_and_k2.0[i]));
        }
        state
    }
}

/// The layer on the public state plus a key.
fn layer(inverse: bool, public: &State<u64>, k1: u64, k2: u64, k3: u64) -> State<u64> {
    let key = Key { k1, k2, k3 };
    if inverse {
        let mut state = public.xor(&key.output_lanes());
        state.inverse_sbox();
        state
    } else {
        let mut state = key.start(public);
        state.sbox();
        state
    }
}

/// An Ascon lane over K.
#[derive(Clone, Copy)]
struct WireLane([Gf128; 64]);

impl WireLane {
    /// The `len` elements from `start` on, and then zeros.
    fn read(point: &[Gf128], start: usize, len: usize) -> Self {
        let mut lane = [Gf128::ZERO; 64];
        for i in 0..len {
            lane[i] = point[start + i];
        }
        Self(lane)
    }

    /// The product with a public lane of bits.
    fn select(&self, bits: u64) -> Self {
        Self::from_bits(bits).and(self)
    }
}

impl Lane for WireLane {
    fn from_bits(bits: u64) -> Self {
        let mut lane = [Gf128::ZERO; 64];
        for i in 0..64 {
            lane[i] = Gf128::from_bit((bits >> i) & 1);
        }
        Self(lane)
    }

    fn xor(&self, other: &Self) -> Self {
        let mut lane = self.0;
        for i in 0..64 {
            lane[i] += other.0[i];
        }
        Self(lane)
    }

    fn and(&self, other: &Self) -> Self {
        let mut lane = self.0;
        mul_each(&mut lane, &other.0);
        Self(lane)
    }

    fn not(&self) -> Self {
        let mut lane = self.0;
        for i in 0..64 {
            lane[i] += Gf128::ONE;
        }
        Self(lane)
    }

    fn add_rotations(&self, a: u32, b: u32) -> Self {
        let (x, a, b) = (&self.0, a as usize, b as usize);
        let mut lane = self.0;
        for i in 0..64 {
            lane[i] = x[i] + x[(i + a) % 64] + x[(i + b) % 64];
        }
        Self(lane)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn witness_is_erased() {
        let mut witness = Witness(Bits([u64::MAX; WITNESS_WORDS]));
        witness.erase();
        assert_eq!(witness.0.0, [0; WITNESS_WORDS]);
    }

    #[test]
    fn a_drop_erases() {
        let witness = Witness(Bits([u64::MAX; WITNESS_WORDS]));
        assert!(crate::after_drop::zero(witness, |w| &w.0.0));
    }
}
