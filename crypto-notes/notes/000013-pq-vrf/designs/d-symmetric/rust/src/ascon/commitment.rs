//! The self-binding public key `(seed, p1, p2)`. With `w` the lifted key,
//!
//! ```text
//! (z1, z2) = P_11(H(seed) + (k1, 0, k3, 0, k2))
//! p1 = z1 + M1·w,   where M1 is drawn from H(seed)
//! p2 = z2 + M2·w,   where M2 is drawn from H(seed, p1)
//! ```
//!
//! Few keys share `p1`, and `M2` separates them because it is drawn once they are fixed.

use super::function::{Key, LiftedKey};
use super::state::{STATE_BYTES, State, load_state, state_bytes};
use crate::oracle;

const HALF_BYTES: usize = STATE_BYTES / 2;
const HALF_ROWS: usize = 8 * HALF_BYTES;

/// A row of `M1` or `M2`, in the layout of the lifted key. Its last 56 bits are unused.
pub type MatrixRow = [u64; 4];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyCommitment(pub [u8; Self::BYTES]);

impl KeyCommitment {
    pub const SEED_BYTES: usize = 16;
    pub const BYTES: usize = Self::SEED_BYTES + STATE_BYTES;
    /// Where `p2` starts.
    const SECOND: usize = Self::SEED_BYTES + HALF_BYTES;

    pub fn new(seed: &[u8; Self::SEED_BYTES], key: Key) -> Self {
        let point = load_state(&oracle::key_point(seed), 0);
        let z = state_bytes(&key.middle_state(&point).forwards(6, 11));
        let mut bytes = [0; Self::BYTES];
        bytes[..Self::SEED_BYTES].copy_from_slice(seed);
        bytes[Self::SEED_BYTES..].copy_from_slice(&z);

        let matrix_key = oracle::first_matrix(seed);
        add_product(&mut bytes, Self::SEED_BYTES, &matrix_key, &key.lifted());
        let matrix_key = oracle::second_matrix(&bytes[..Self::SECOND]);
        add_product(&mut bytes, Self::SECOND, &matrix_key, &key.lifted());
        Self(bytes)
    }

    pub fn seed(&self) -> &[u8] {
        &self.0[..Self::SEED_BYTES]
    }

    /// `H(seed)`.
    pub(super) fn point(&self) -> State<u64> {
        load_state(&oracle::key_point(self.seed()), 0)
    }

    /// `(p1, p2)`.
    pub(super) fn masked_state(&self) -> State<u64> {
        load_state(&self.0, Self::SEED_BYTES)
    }

    /// The rows of `M1`, followed by those of `M2`.
    pub(super) fn matrix(&self) -> Vec<MatrixRow> {
        let mut rows = Vec::with_capacity(2 * HALF_ROWS);
        draw_matrix(&oracle::first_matrix(self.seed()), &mut rows);
        draw_matrix(&oracle::second_matrix(&self.0[..Self::SECOND]), &mut rows);
        rows
    }
}

/// Appends the rows of a matrix.
fn draw_matrix(matrix_key: &[u8; 32], rows: &mut Vec<MatrixRow>) {
    let blocks = oracle::keystream(&oracle::aes256(matrix_key), 0, 2 * HALF_ROWS);
    for i in 0..HALF_ROWS {
        let (low, high) = (blocks[2 * i].bits(), blocks[2 * i + 1].bits());
        rows.push([
            low as u64,
            (low >> 64) as u64,
            high as u64,
            (high >> 64) as u64,
        ]);
    }
}

/// Adds the product of a matrix and the lifted key to the bits from byte `at`.
fn add_product(
    bytes: &mut [u8; KeyCommitment::BYTES],
    at: usize,
    matrix_key: &[u8; 32],
    key: &LiftedKey<u64>,
) {
    let mut rows = Vec::with_capacity(HALF_ROWS);
    draw_matrix(matrix_key, &mut rows);
    for i in 0..HALF_ROWS {
        bytes[at + i / 8] ^= row_product(&rows[i], key) << (i % 8);
    }
}

fn row_product(row: &MatrixRow, key: &LiftedKey<u64>) -> u8 {
    let terms = (row[0] & key[0]) ^ (row[1] & key[1]) ^ (row[2] & key[2]) ^ (row[3] & key[3]);
    (terms.count_ones() % 2) as u8
}
