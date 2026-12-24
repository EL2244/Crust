//! The values on which constraints are evaluated.
//!
//! For a committed w the prover holds a tag v, and the verifier holds q = wΔ + v. Put Z = 1/Δ.
//! The prover computes on the polynomials w + vZ, and the verifier on their values qZ. So a
//! constraint is written once, and multiplying its result by Δ^9 makes it homogeneous.

use super::DEGREE;
use crate::field::Gf128;

/// A commutative ring that contains the field: [`Polynomial`] for the prover, and the field itself
/// for the verifier.
pub trait Ring: Copy {
    fn constant(value: Gf128) -> Self;
    fn plus(self, other: Self) -> Self;
    fn times(self, other: Self) -> Self;
    fn scale(self, scalar: Gf128) -> Self;
}

impl Ring for Gf128 {
    #[inline]
    fn constant(value: Gf128) -> Self {
        value
    }

    #[inline]
    fn plus(self, other: Self) -> Self {
        self.add(other)
    }

    #[inline]
    fn times(self, other: Self) -> Self {
        self.mul(other)
    }

    #[inline]
    fn scale(self, scalar: Gf128) -> Self {
        self.mul(scalar)
    }
}

/// A polynomial in Z. Its degree is a bound that follows from the formula, so it is public.
#[derive(Clone, Copy)]
pub struct Polynomial {
    pub(super) coefficients: [Gf128; DEGREE + 1],
    degree: usize,
}

impl Polynomial {
    pub fn committed(value: Gf128, tag: Gf128) -> Self {
        let mut line = Self::constant(value);
        line.coefficients[1] = tag;
        line.degree = 1;
        line
    }
}

impl Ring for Polynomial {
    fn constant(value: Gf128) -> Self {
        let mut coefficients = [Gf128::zero(); DEGREE + 1];
        coefficients[0] = value;
        Self {
            coefficients,
            degree: 0,
        }
    }

    fn plus(mut self, other: Self) -> Self {
        for i in 0..DEGREE + 1 {
            self.coefficients[i] = self.coefficients[i].add(other.coefficients[i]);
        }
        if other.degree > self.degree {
            self.degree = other.degree;
        }
        self
    }

    /// The degrees must add up to at most [`DEGREE`].
    fn times(self, other: Self) -> Self {
        let mut coefficients = [Gf128::zero(); DEGREE + 1];
        for i in 0..self.degree + 1 {
            for j in 0..other.degree + 1 {
                let product = self.coefficients[i].mul(other.coefficients[j]);
                coefficients[i + j] = coefficients[i + j].add(product);
            }
        }
        Self {
            coefficients,
            degree: self.degree + other.degree,
        }
    }

    fn scale(mut self, scalar: Gf128) -> Self {
        for i in 0..self.degree + 1 {
            self.coefficients[i] = self.coefficients[i].mul(scalar);
        }
        self
    }
}
