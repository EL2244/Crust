//! E as a Boolean circuit, with one layer of 320 AND gates for each round.
//!
//! A list proof hashes its circuit, so the gates are made in the same order as in `circuits.py`. A
//! state is a list of 320 wires, lane by lane.

use vrf_primitives::ascon::{ROTATIONS, ROUNDS, round_constant};

use super::KeySize;
use crate::field::Gf320;
use crate::list::{Builder, Wire};

/// Adds `terms` to the wires from place `start` on.
pub fn add(builder: &mut Builder, state: &mut [Wire], start: usize, terms: &[Wire]) {
    for i in 0..terms.len() {
        state[start + i] = builder.xor(state[start + i], terms[i]);
    }
}

pub fn add_constant(builder: &mut Builder, state: &mut [Wire], constant: Gf320) {
    for i in 0..Gf320::BITS {
        if constant.bit(i).is_set() {
            state[i] = builder.not(state[i]);
        }
    }
}

/// Multiplies by a nonzero constant. The output bits share their sums of four input wires.
pub fn scale(builder: &mut Builder, state: &[Wire], factor: Gf320) -> Vec<Wire> {
    let mut columns = Vec::with_capacity(Gf320::BITS);
    let mut column = factor;
    for _ in 0..Gf320::BITS {
        columns.push(column);
        column = column.mul(Gf320([2, 0, 0, 0, 0]));
    }
    let mut out = Vec::with_capacity(Gf320::BITS);
    for row in 0..Gf320::BITS {
        let mut total = None;
        for group in 0..Gf320::BITS / 4 {
            let subtotal = sum_of_four(builder, state, &columns, row, 4 * group);
            if let Some(wire) = subtotal {
                total = Some(builder.add_to(total, wire));
            }
        }
        // An invertible matrix has no zero row.
        out.push(total.unwrap());
    }
    out
}

fn sum_of_four(
    builder: &mut Builder,
    state: &[Wire],
    columns: &[Gf320],
    row: usize,
    start: usize,
) -> Option<Wire> {
    let mut sum = None;
    for i in start..start + 4 {
        if columns[i].bit(row).is_set() {
            sum = Some(builder.add_to(sum, state[i]));
        }
    }
    sum
}

/// Applies E, under the key with these wires.
pub fn encrypt(builder: &mut Builder, state: &mut Vec<Wire>, size: KeySize, key: &[Wire]) {
    let lanes = size.input_lanes();
    add(builder, state, 64 * lanes[0], &key[..64]);
    add(builder, state, 64 * lanes[1], &key[64..128]);
    add(builder, state, 64 * lanes[2], &key[128..]);
    for round in 0..ROUNDS {
        *state = sbox(builder, state, round);
        if round == ROUNDS - 1 {
            add(builder, state, 64 * 3, &key[..128]);
        }
        *state = linear(builder, state);
    }
}

/// Adds one lane to another.
fn mix(builder: &mut Builder, state: &mut [Wire], target: usize, source: usize) {
    for i in 0..64 {
        state[64 * target + i] = builder.xor(state[64 * target + i], state[64 * source + i]);
    }
}

/// The round constant and the S-boxes.
fn sbox(builder: &mut Builder, state: &mut [Wire], round: usize) -> Vec<Wire> {
    mix(builder, state, 0, 4);
    mix(builder, state, 4, 3);
    mix(builder, state, 2, 1);
    add_constant(builder, state, Gf320([0, 0, round_constant(round), 0, 0]));
    let mut out = Vec::with_capacity(Gf320::BITS);
    for i in 0..Gf320::BITS {
        let (b, c) = (state[(i + 64) % 320], state[(i + 128) % 320]);
        let b_and_c = builder.and(b, c);
        let only_c = builder.xor(b_and_c, c);
        out.push(builder.xor(only_c, state[i]));
    }
    mix(builder, &mut out, 1, 0);
    mix(builder, &mut out, 0, 4);
    mix(builder, &mut out, 3, 2);
    add_constant(builder, &mut out, Gf320([0, 0, u64::MAX, 0, 0]));
    out
}

fn linear(builder: &mut Builder, state: &[Wire]) -> Vec<Wire> {
    let mut out = Vec::with_capacity(Gf320::BITS);
    for i in 0..Gf320::BITS {
        let (lane, column) = (i / 64, i % 64);
        let a = state[64 * lane + (column + ROTATIONS[lane][0] as usize) % 64];
        let b = state[64 * lane + (column + ROTATIONS[lane][1] as usize) % 64];
        let two_terms = builder.xor(state[i], a);
        out.push(builder.xor(two_terms, b));
    }
    out
}
