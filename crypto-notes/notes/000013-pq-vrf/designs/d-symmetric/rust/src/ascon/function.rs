//! The keyed function. With `P` the twelve rounds and `Λ` the linear layer, it is
//!
//! ```text
//! F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2).
//! ```

use super::state::State;
use crate::primitives::bits::load;

#[derive(Clone, Copy)]
pub struct Key {
    pub k1: u64,
    pub k2: u64,
    pub k3: u8,
}

/// The design's 200 bits `w`, as the lanes `k1`, `k2`, `k1 AND k2` and `k3`.
pub type LiftedKey<L> = [L; 4];

pub const LIFTED_KEY_BYTES: usize = 25;

impl Key {
    pub const BYTES: usize = 17;

    pub fn from_bytes(bytes: &[u8; Self::BYTES]) -> Self {
        Self {
            k1: load(bytes, 0, 8) as u64,
            k2: load(bytes, 8, 8) as u64,
            k3: bytes[16],
        }
    }

    pub fn to_bytes(self) -> [u8; Self::BYTES] {
        let mut bytes = [0; Self::BYTES];
        bytes[..8].copy_from_slice(&self.k1.to_le_bytes());
        bytes[8..16].copy_from_slice(&self.k2.to_le_bytes());
        bytes[16] = self.k3;
        bytes
    }

    pub(super) fn lifted(self) -> LiftedKey<u64> {
        [self.k1, self.k2, self.k1 & self.k2, self.k3 as u64]
    }

    /// What is added before the first round.
    pub(super) fn input_mask(self) -> State<u64> {
        State([self.k1, 0, self.k3 as u64, 0, self.k2])
    }

    /// What is added before the last linear layer.
    pub(super) fn output_mask(self) -> State<u64> {
        State([0, 0, 0, self.k1, self.k2])
    }

    /// The state after round 6, to which the prover commits.
    pub(super) fn middle_state(self, point: &State<u64>) -> State<u64> {
        point.xor(&self.input_mask()).forwards(0, 6)
    }

    /// `F(k, point)`.
    pub(super) fn evaluate(self, point: &State<u64>) -> State<u64> {
        let mut mask = self.output_mask();
        mask.linear();
        self.middle_state(point).forwards(6, 12).xor(&mask)
    }
}
