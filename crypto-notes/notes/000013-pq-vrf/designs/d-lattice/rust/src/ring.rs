//! The ring R = Z\[X\]/(X²⁵⁶ + 1), and matrix products over it.
//!
//! Every product is taken modulo the prime q, by a number-theoretic transform. That also serves
//! layers 1 and 2, whose moduli are powers of two: their products stay below 2⁴⁴ in size, so the
//! centred residue modulo q is the exact integer.

mod field;
mod ntt;

pub use field::BACKEND;

use crate::params::PRIME;
use ntt::Spectra;

/// The degree of the ring.
pub const DEGREE: usize = 256;

/// An element of R with small coefficients: a secret, a mask or a response.
pub type Poly = [i32; DEGREE];

/// An element of R reduced by a layer's modulus, with coefficients in `0..modulus`.
pub type Residues = [i64; DEGREE];

/// Multiplies by X.
pub fn multiply_by_x(f: &mut Poly) {
    let old = *f;
    f[0] = -old[DEGREE - 1];
    for n in 1..DEGREE {
        f[n] = old[n - 1];
    }
}

/// Maps `-q..q` to `0..q`.
pub fn raise(x: i64) -> i64 {
    x + ((x >> 63) & PRIME)
}

/// Maps `0..q` to the representative of least size.
pub const fn centre(x: i64) -> i64 {
    x - (((PRIME / 2 - x) >> 63) & PRIME)
}

/// A public matrix over R, stored transformed.
#[derive(Clone)]
pub struct Matrix {
    rows: Vec<Spectra>,
}

impl Matrix {
    /// Takes the entries row by row.
    pub fn new(entries: &[Residues], columns: usize) -> Self {
        let mut rows = Vec::new();
        for i in 0..entries.len() / columns {
            rows.push(Spectra::of_row(&entries[i * columns..(i + 1) * columns]));
        }
        Self { rows }
    }

    /// A·v modulo q.
    pub fn product(&self, v: &[Poly]) -> Vec<Residues> {
        let v = Spectra::of_vector(v);
        let mut result = Vec::with_capacity(self.rows.len());
        for i in 0..self.rows.len() {
            result.push(ntt::inner_product(&self.rows[i], &v));
        }
        result
    }

    /// A·v + B·w modulo q, for matrices of equal height.
    pub fn sum_of_products(&self, v: &[Poly], other: &Self, w: &[Poly]) -> Vec<Residues> {
        let v = Spectra::of_vector(v);
        let w = Spectra::of_vector(w);
        let mut result = Vec::with_capacity(self.rows.len());
        for i in 0..self.rows.len() {
            result.push(ntt::sum_of_inner_products(&self.rows[i], &v, &other.rows[i], &w));
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::xof;
    use crate::params::{MAX_QUOTIENT, Shape};
    use crate::sample;

    fn schoolbook(row: &[Residues], vector: &[Poly]) -> Residues {
        let mut sum = [0i128; DEGREE];
        for (a, mut z) in row.iter().zip(vector.iter().copied()) {
            for &a in a {
                for (sum, &z) in sum.iter_mut().zip(&z) {
                    *sum += i128::from(a) * i128::from(z);
                }
                multiply_by_x(&mut z);
            }
        }
        sum.map(|x| x.rem_euclid(PRIME.into()) as i64)
    }

    fn check(row: &[Residues], vector: &[Poly]) {
        let product = Matrix::new(row, row.len()).product(vector);
        assert_eq!(product, [schoolbook(row, vector)]);
        if row.len() > 1 {
            let (first, rest) = (Matrix::new(&row[..1], 1), Matrix::new(&row[1..], row.len() - 1));
            assert_eq!(first.sum_of_products(&vector[..1], &rest, &vector[1..]), product);
        }
    }

    /// The width of a binding row with its entry of t₇, which is the widest sum in the scheme.
    const WIDEST: usize = 37;

    #[test]
    fn centring_turns_just_above_half_the_prime() {
        assert_eq!([0, PRIME / 2, PRIME / 2 + 1, PRIME - 1].map(centre), [0, PRIME / 2, -(PRIME / 2), -1]);
    }

    #[test]
    fn random_products_match_the_schoolbook() {
        let mut stream = xof(0, &[]);
        for columns in [1, 4, 10, WIDEST] {
            let row = sample::uniform(&mut stream, Shape { rows: 1, columns, modulus: PRIME, bits: 48 });
            let vector = sample::uniform(&mut stream, Shape { rows: 1, columns, modulus: 1 << 24, bits: 24 });
            let signed = |f: &Residues| f.map(|x| x as i32 - (1 << 23));
            check(&row, &vector.iter().map(signed).collect::<Vec<_>>());
        }
    }

    /// A hostile key can choose its coefficients or, through a constant, all of its spectrum.
    #[test]
    fn extreme_products_match_the_schoolbook() {
        for a in [0, 1, PRIME / 2, PRIME / 2 + 1, PRIME - 1] {
            for z in [-1, 0, 1, MAX_QUOTIENT] {
                check(&[[a; DEGREE]; WIDEST], &[[z; DEGREE]; WIDEST]);

                let (mut constant_a, mut constant_z) = ([0; DEGREE], [0; DEGREE]);
                (constant_a[0], constant_z[0]) = (a, z);
                check(&[constant_a; WIDEST], &[constant_z; WIDEST]);
            }
        }
    }
}
