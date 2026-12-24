//! The function of the design's section 2.
//!
//! With P the Ascon permutation and Λ its linear layer,
//!
//! ```text
//! F(k, h) = P(h + (k1, 0, k3, 0, k2)) + Λ(0, 0, 0, k1, k2),
//! pk = F(k, H("key")),    v = F(k, H("input", x)),    output = H′(x, v).
//! ```

use vrf_primitives::ascon::{Lane, ROUNDS, State};

/// A key of 160 bits. The top half of `k3` is zero.
#[derive(Clone, Copy, Default)]
pub struct Key<L = u64> {
    pub k1: L,
    pub k2: L,
    pub k3: L,
}

impl<L: Lane> Key<L> {
    /// F(k, h).
    pub fn apply(&self, point: &State<L>) -> State<L> {
        self.finish(self.start(point), 0)
    }

    /// The input of P.
    pub fn start(&self, point: &State<L>) -> State<L> {
        let zero = L::from_bits(0);
        point.xor(&State([self.k1, zero, self.k3, zero, self.k2]))
    }

    /// Completes F from the state after `rounds` rounds.
    pub fn finish(&self, state: State<L>, rounds: usize) -> State<L> {
        let mut mask = self.output_lanes();
        mask.linear();
        state.forwards(rounds, ROUNDS).xor(&mask)
    }

    /// What F adds to the output of P, before the linear layer.
    pub fn output_lanes(&self) -> State<L> {
        let zero = L::from_bits(0);
        State([zero, zero, zero, self.k1, self.k2])
    }
}
