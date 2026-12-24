use vrf_primitives::field;

/// An element of the proofs' field K, with modulus X^128 + X^7 + X^2 + X + 1.
#[derive(Clone, Copy)]
pub struct Gf128(u128);

impl Gf128 {
    #[inline]
    pub fn new(bits: u128) -> Self {
        Self(bits)
    }

    #[inline]
    pub fn bits(self) -> u128 {
        self.0
    }

    #[inline]
    pub fn add(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }

    #[inline]
    pub fn mul(self, other: Self) -> Self {
        Self(field::mul(self.0, other.0))
    }
}

/// A sum of products, so that many can share one reduction.
#[derive(Clone, Copy)]
pub struct Unreduced(field::Unreduced);

impl Unreduced {
    #[inline]
    pub fn zero() -> Self {
        Self(field::Unreduced::zero())
    }

    #[inline]
    pub fn add_product(&mut self, a: Gf128, b: Gf128) {
        self.0.add_product(a.0, b.0);
    }

    #[inline]
    pub fn reduce(self) -> Gf128 {
        Gf128(self.0.reduce())
    }
}

/// The product of two polynomials of degree below 64.
#[inline]
pub fn clmul(a: u64, b: u64) -> u128 {
    field::clmul(a, b)
}
