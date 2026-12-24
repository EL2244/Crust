//! A lane over K, on which Ascon's rounds act as polynomials.

use vrf_primitives::ascon::Lane;

use crate::primitives::field::Gf128;

/// One element of K in place of each bit of a lane.
#[derive(Clone, Copy)]
#[repr(align(64))]
pub struct Wires(pub [Gf128; 64]);

impl Wires {
    /// The `len ≤ 64` elements from place `at`, and then zeros.
    pub fn load(point: &[Gf128], at: usize, len: usize) -> Self {
        let mut wires = [Gf128::ZERO; 64];
        for j in 0..len {
            wires[j] = point[at + j];
        }
        Self(wires)
    }

    /// Adds the elements of `other` that the public `bits` select. This takes variable time.
    #[inline]
    pub fn add_selected(&mut self, other: &Self, mut bits: u64) {
        while bits != 0 {
            let j = bits.trailing_zeros() as usize;
            self.0[j] += other.0[j];
            bits &= bits - 1;
        }
    }
}

impl Lane for Wires {
    #[inline]
    fn from_bits(bits: u64) -> Self {
        let mut wires = [Gf128::ZERO; 64];
        for j in 0..64 {
            wires[j] = Gf128::new(((bits >> j) & 1) as u128);
        }
        Self(wires)
    }

    #[inline]
    fn xor(&self, other: &Self) -> Self {
        let mut wires = self.0;
        for j in 0..64 {
            wires[j] += other.0[j];
        }
        Self(wires)
    }

    #[inline]
    fn and(&self, other: &Self) -> Self {
        let mut wires = [Gf128::ZERO; 64];
        for j in 0..64 {
            wires[j] = self.0[j] * other.0[j];
        }
        Self(wires)
    }

    #[inline]
    fn not(&self) -> Self {
        let mut wires = self.0;
        for j in 0..64 {
            wires[j] += Gf128::ONE;
        }
        Self(wires)
    }

    #[inline]
    fn add_rotations(&self, a: u32, b: u32) -> Self {
        let (a, b) = (a as usize % 64, b as usize % 64);
        let mut twice = [Gf128::ZERO; 128];
        twice[..64].copy_from_slice(&self.0);
        twice[64..].copy_from_slice(&self.0);
        let mut wires = self.0;
        for j in 0..64 {
            wires[j] += twice[a + j] + twice[b + j];
        }
        Self(wires)
    }
}
