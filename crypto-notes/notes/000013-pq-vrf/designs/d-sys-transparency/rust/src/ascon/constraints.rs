//! A call to E with public input and output, as equations of degree 9.
//!
//! The witness holds the *lifted key* (k1, k2, k1 AND k2, k3), in which the first and last rounds
//! are affine. For each call it holds the *midpoint*, which is the state after six rounds. Five
//! rounds remain on each side. Three run forwards (degree 2³) to meet two run backwards (degree 3²).
//!
//! A state is a list of 320 values, lane by lane.

use vrf_primitives::ascon::{ROTATIONS, ROUNDS, State, round_constant};

use super::{Key, KeySize};
use crate::bits::{self, Bit};
use crate::field::{Gf128, Gf320};
use crate::vole::Ring;

pub const MIDPOINT_BITS: usize = 320;

pub fn lifted_key_bits(size: KeySize) -> usize {
    size.bits() + 64
}

/// The prover's witness.
impl Key {
    /// Adds the lifted key to a string, from place `start` on.
    pub fn put_lifted(&self, string: &mut [u64], start: usize) {
        let [k1, k2, k3] = self.words;
        let lifted = [k1, k2, k1 & k2, k3];
        bits::put_all(string, start, &lifted, lifted_key_bits(self.size));
    }

    pub fn put_midpoint(&self, string: &mut [u64], start: usize, input: Gf320) {
        let midpoint = self.rounds(input, ROUNDS / 2);
        bits::put_all(string, start, &midpoint.0, MIDPOINT_BITS);
    }
}

/// Appends the bits of the key itself, taken from the committed bits of a lifted key.
pub fn push_key_bits<R: Ring>(lifted: &[R], out: &mut Vec<R>) {
    out.extend_from_slice(&lifted[..128]);
    out.extend_from_slice(&lifted[192..]);
}

/// Appends the 64 values that vanish if the key is correctly lifted.
pub fn check_lifting<R: Ring>(lifted: &[R], out: &mut Vec<R>) {
    for i in 0..64 {
        out.push(lifted[i].times(lifted[64 + i]).plus(lifted[128 + i]));
    }
}

/// Appends the 640 values that vanish if E takes `input` to `output` through `midpoint`.
pub fn check_call<R: Ring>(
    size: KeySize,
    lifted: &[R],
    input: Gf320,
    output: Gf320,
    midpoint: &[R],
    out: &mut Vec<R>,
) {
    let mut before_first = State(input.0);
    before_first.add_constant(0);
    let first = keyed_sbox(false, before_first.0, size.input_lanes(), lifted);
    let after_first = spread(&first, 0);
    push_sums(
        &forwards(after_first, 1, 4),
        &backwards(midpoint.to_vec(), 4, 6),
        out,
    );

    let mut after_last = State(output.0);
    after_last.inverse_linear();
    let mut before_last = keyed_sbox(true, after_last.0, [3, 4, 0], &lifted[..192]);
    add_constant(&mut before_last, ROUNDS - 1);
    push_sums(
        &forwards(midpoint.to_vec(), 6, 9),
        &backwards(before_last, 9, 11),
        out,
    );
}

fn push_sums<R: Ring>(left: &[R], right: &[R], out: &mut Vec<R>) {
    for i in 0..Gf320::BITS {
        out.push(left[i].plus(right[i]));
    }
}

/// The S-boxes, or their inverses, on a public state.
fn public_sbox(inverse: bool, state: [u64; 5]) -> Gf320 {
    let mut state = State(state);
    if inverse {
        state.inverse_sbox();
    } else {
        state.sbox();
    }
    Gf320(state.0)
}

/// The same, after adding 1 to every bit of a lane.
fn flipped_sbox(inverse: bool, mut state: [u64; 5], lane: usize) -> Gf320 {
    state[lane] = !state[lane];
    public_sbox(inverse, state)
}

/// A layer of S-boxes on a public state plus the key, interpolated in the key's bits.
///
/// The lane of k3 is one that the S-box never multiplies by those of k1 or k2.
fn keyed_sbox<R: Ring>(inverse: bool, public: [u64; 5], lanes: [usize; 3], lifted: &[R]) -> Vec<R> {
    let at_zero = public_sbox(inverse, public);
    let along_k1 = at_zero.add(flipped_sbox(inverse, public, lanes[0]));
    let along_k2 = at_zero.add(flipped_sbox(inverse, public, lanes[1]));
    let along_k3 = at_zero.add(flipped_sbox(inverse, public, lanes[2]));
    let mut flipped = public;
    flipped[lanes[1]] = !flipped[lanes[1]];
    let corner = public_sbox(inverse, flipped).add(flipped_sbox(inverse, flipped, lanes[0]));

    let mut state = Vec::with_capacity(Gf320::BITS);
    for i in 0..Gf320::BITS {
        state.push(R::constant(Gf128::from_bit(at_zero.bit(i))));
    }
    add_word(&mut state, along_k1, &lifted[..64]);
    add_word(&mut state, along_k2, &lifted[64..128]);
    add_word(&mut state, along_k1.add(corner), &lifted[128..192]);
    add_word(&mut state, along_k3, &lifted[192..]);
    state
}

/// Adds bit j of a word to column j, in the places that the coefficients name. The word may be short.
fn add_word<R: Ring>(state: &mut [R], coefficients: Gf320, word: &[R]) {
    for i in 0..Gf320::BITS {
        if coefficients.bit(i).is_set() && i % 64 < word.len() {
            state[i] = state[i].plus(word[i % 64]);
        }
    }
}

fn forwards<R: Ring>(mut state: Vec<R>, start: usize, end: usize) -> Vec<R> {
    for round in start..end {
        add_constant(&mut state, round);
        sbox_layer(false, &mut state);
        state = spread(&state, 0);
    }
    state
}

fn backwards<R: Ring>(mut state: Vec<R>, start: usize, end: usize) -> Vec<R> {
    for i in 0..end - start {
        // Λ^63, since Λ^64 is the identity.
        for n in 0..6 {
            state = spread(&state, n);
        }
        sbox_layer(true, &mut state);
        add_constant(&mut state, end - 1 - i);
    }
    state
}

fn add_constant<R: Ring>(state: &mut [R], round: usize) {
    let constant = [round_constant(round)];
    for i in 0..64 {
        let bit = Gf128::from_bit(Bit::of(&constant, i));
        state[128 + i] = state[128 + i].plus(R::constant(bit));
    }
}

/// Λ^(2^n). Squaring Λ doubles its rotations.
fn spread<R: Ring>(state: &[R], n: usize) -> Vec<R> {
    let mut out = Vec::with_capacity(Gf320::BITS);
    for i in 0..Gf320::BITS {
        let (lane, column) = (i / 64, i % 64);
        let a = (ROTATIONS[lane][0] as usize) << n;
        let b = (ROTATIONS[lane][1] as usize) << n;
        let sum = state[i].plus(state[64 * lane + (column + a) % 64]);
        out.push(sum.plus(state[64 * lane + (column + b) % 64]));
    }
    out
}

fn sbox_layer<R: Ring>(inverse: bool, state: &mut [R]) {
    for i in 0..64 {
        let column = [
            state[i],
            state[64 + i],
            state[128 + i],
            state[192 + i],
            state[256 + i],
        ];
        let image = if inverse {
            inverse_sbox(column)
        } else {
            sbox(column)
        };
        state[i] = image[0];
        state[64 + i] = image[1];
        state[128 + i] = image[2];
        state[192 + i] = image[3];
        state[256 + i] = image[4];
    }
}

/// The S-box in algebraic normal form.
///
/// A shorter formula would agree on bits, but as another polynomial it would change the proof.
fn sbox<R: Ring>(x: [R; 5]) -> [R; 5] {
    let [a, b, c, d, e] = x;
    let (ab, bc, be) = (a.times(b), b.times(c), b.times(e));
    let middle = b.plus(c);
    let front = a.plus(middle).plus(d);
    [
        front.plus(ab).plus(bc).plus(be),
        front.plus(e).plus(bc).plus(middle.times(d)),
        R::constant(Gf128::one())
            .plus(middle)
            .plus(e)
            .plus(d.times(e)),
        front.plus(e).plus(a.times(d.plus(e))),
        b.plus(d).plus(e).plus(ab).plus(be),
    ]
}

/// The inverse of the S-box in algebraic normal form.
fn inverse_sbox<R: Ring>(x: [R; 5]) -> [R; 5] {
    let [a, b, c, d, e] = x;
    let one = R::constant(Gf128::one());
    let (ab, ac, bc, cd) = (a.times(b), a.times(c), b.times(c), c.times(d));
    let (ce, de) = (c.times(e), d.times(e));
    let (ace, bce, acd) = (ac.times(e), bc.times(e), ac.times(d));
    let front = a.plus(b).plus(c);
    let shared = ac.plus(bc).plus(ce).plus(ace).plus(bce);
    let first = one.plus(b).plus(c).plus(d).plus(ab).plus(cd);
    let third = one.plus(front).plus(e).plus(cd).plus(de).plus(shared);
    let products = ab.times(c.plus(d)).plus(b.times(d.plus(de)));
    [
        first.plus(acd).plus(front.times(de)),
        a.plus(b).plus(e).plus(ac).plus(cd).plus(ace),
        third.plus(products),
        b.plus(d).plus(e).plus(b.times(e)).plus(shared),
        d.plus(ab).plus(cd).plus(acd).plus(c.times(de)).plus(shared),
    ]
}
