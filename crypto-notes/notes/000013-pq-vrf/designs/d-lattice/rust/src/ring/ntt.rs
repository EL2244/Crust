//! The negacyclic number-theoretic transform.
//!
//! It has Pease's constant geometry. Every stage pairs entry i with entry i + 128, and writes the
//! results to entries 2i and 2i + 1. So each stage is the same flat loop, which can be vectorised
//! without intrinsics.

use super::field::{Accumulator, Constant, Fq, LANES};
use super::{DEGREE, Poly, Residues};
use crate::params::PRIME;

const HALF: usize = 128;
const STAGES: usize = 8;
const GROUPS: usize = DEGREE / LANES;

type Values = [Fq; DEGREE];
type Twiddles = [Constant; HALF];

const fn power(base: i64, mut exponent: i64) -> i64 {
    let mut result = 1;
    let mut square = base as i128;
    while exponent > 0 {
        if exponent % 2 == 1 {
            result = result * square % PRIME as i128;
        }
        square = square * square % PRIME as i128;
        exponent /= 2;
    }
    result as i64
}

/// A root of X²⁵⁶ + 1 modulo q, its inverse, and the inverse of 256.
const ROOT: i64 = 111_395_257_068_977;
const INVERSE_ROOT: i64 = 58_431_343_920_990;
const INVERSE_DEGREE: i64 = 280_374_796_615_681;

const _: () = assert!(power(ROOT, DEGREE as i64) == PRIME - 1);
const _: () = assert!(power(ROOT, 2 * DEGREE as i64 - 1) == INVERSE_ROOT);
const _: () = assert!(power(DEGREE as i64, PRIME - 2) == INVERSE_DEGREE);

static FORWARD: [Twiddles; STAGES] = twiddles(ROOT);
static INVERSE: [Twiddles; STAGES] = twiddles(INVERSE_ROOT);

const fn twiddles(root: i64) -> [Twiddles; STAGES] {
    let mut table = [[Constant::new(0); HALF]; STAGES];
    let mut k = 0;
    while k < STAGES * HALF {
        let (stage, i) = (k / HALF, k % HALF);
        // The low bits of i say which factor of X²⁵⁶ + 1 this butterfly splits.
        let factor = (1 << stage) + i % (1 << stage);
        table[stage][i] = Constant::new(power(root, (factor as u8).reverse_bits() as i64));
        k += 1;
    }
    table
}

fn forward_stage(from: &Values, to: &mut Values, twiddles: &Twiddles) {
    for i in 0..HALF {
        let u = from[i];
        let v = from[i + HALF] * twiddles[i];
        to[2 * i] = u + v;
        to[2 * i + 1] = u - v;
    }
}

fn inverse_stage(from: &Values, to: &mut Values, twiddles: &Twiddles) {
    for i in 0..HALF {
        let u = from[2 * i];
        let v = from[2 * i + 1];
        to[i] = u + v;
        to[i + HALF] = (u - v) * twiddles[i];
    }
}

/// Each stage adds only a reduced product to the size of an entry.
fn forward(values: &mut Values) {
    let mut scratch = [Fq::ZERO; DEGREE];
    for pair in 0..STAGES / 2 {
        forward_stage(values, &mut scratch, &FORWARD[2 * pair]);
        forward_stage(&scratch, values, &FORWARD[2 * pair + 1]);
    }
}

/// Undoes [`forward`], except for a factor of 256. Each stage can double the size of an entry.
fn inverse(values: &mut Values) {
    let mut scratch = [Fq::ZERO; DEGREE];
    for pair in 0..STAGES / 2 {
        inverse_stage(values, &mut scratch, &INVERSE[STAGES - 1 - 2 * pair]);
        inverse_stage(&scratch, values, &INVERSE[STAGES - 2 - 2 * pair]);
    }
}

/// A vector over R, as the values of its elements at the roots of X²⁵⁶ + 1.
///
/// The elements are interleaved in tiles of [`LANES`] values. So an inner product reads memory in
/// order, and keeps its sums in registers.
#[derive(Clone)]
pub struct Spectra {
    rank: usize,
    tiles: Vec<Tile>,
}

#[derive(Clone, Copy)]
#[repr(align(32))]
struct Tile([Fq; LANES]);

impl Spectra {
    pub fn of_vector(vector: &[Poly]) -> Self {
        let mut spectra = Self::zero(vector.len());
        for index in 0..vector.len() {
            let mut values = [Fq::ZERO; DEGREE];
            for n in 0..DEGREE {
                values[n] = Fq::new(vector[index][n] as i64);
            }
            spectra.set(index, values);
        }
        spectra
    }

    /// A row of a matrix is divided by 256 in advance, to spare [`inverse`] the work.
    pub fn of_row(row: &[Residues]) -> Self {
        const SCALE: Constant = Constant::new(INVERSE_DEGREE);
        let mut spectra = Self::zero(row.len());
        for index in 0..row.len() {
            let mut values = [Fq::ZERO; DEGREE];
            for n in 0..DEGREE {
                values[n] = Fq::new(row[index][n]) * SCALE;
            }
            spectra.set(index, values);
        }
        spectra
    }

    fn zero(rank: usize) -> Self {
        Self { rank, tiles: vec![Tile([Fq::ZERO; LANES]); rank * GROUPS] }
    }

    /// Transforms the coefficients of one element, and stores the result.
    fn set(&mut self, index: usize, mut values: Values) {
        forward(&mut values);
        for group in 0..GROUPS {
            let mut tile = [Fq::ZERO; LANES];
            for lane in 0..LANES {
                tile[lane] = values[group * LANES + lane];
            }
            self.tiles[group * self.rank + index] = Tile(tile);
        }
    }
}

/// Adds the products at the roots of one group. The two vectors have the same rank.
#[inline(always)]
fn accumulate(sums: &mut [Accumulator; LANES], row: &Spectra, vector: &Spectra, group: usize) {
    let rank = row.rank;
    let a = &row.tiles[group * rank..(group + 1) * rank];
    let z = &vector.tiles[group * rank..(group + 1) * rank];
    for index in 0..rank {
        for lane in 0..LANES {
            sums[lane] = sums[lane].add_product(a[index].0[lane], z[index].0[lane]);
        }
    }
}

#[inline(always)]
fn store(values: &mut Values, group: usize, sums: &[Accumulator; LANES]) {
    for lane in 0..LANES {
        values[group * LANES + lane] = sums[lane].finish();
    }
}

fn coefficients(mut values: Values) -> Residues {
    inverse(&mut values);
    let mut result = [0; DEGREE];
    for n in 0..DEGREE {
        result[n] = values[n].canonical();
    }
    result
}

/// The inner product of a row with a vector, which may have 40 elements.
pub fn inner_product(row: &Spectra, vector: &Spectra) -> Residues {
    let mut values = [Fq::ZERO; DEGREE];
    for group in 0..GROUPS {
        let mut sums = [Accumulator::ZERO; LANES];
        accumulate(&mut sums, row, vector, group);
        store(&mut values, group, &sums);
    }
    coefficients(values)
}

/// The sum of two inner products, whose vectors may have 40 elements in all.
pub fn sum_of_inner_products(a: &Spectra, v: &Spectra, b: &Spectra, w: &Spectra) -> Residues {
    let mut values = [Fq::ZERO; DEGREE];
    for group in 0..GROUPS {
        let mut sums = [Accumulator::ZERO; LANES];
        accumulate(&mut sums, a, v, group);
        accumulate(&mut sums, b, w, group);
        store(&mut values, group, &sums);
    }
    coefficients(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first coefficient is the sum of the whole spectrum, which a hostile key can choose.
    #[test]
    fn a_spectrum_at_half_the_prime_is_summed_exactly() {
        let mut values = [Fq::new(PRIME / 2); DEGREE];
        values[0] = Fq::new(PRIME / 2 - 1);
        assert_eq!(coefficients(values)[0], (DEGREE as i64 * (PRIME / 2) - 1) % PRIME);
    }
}
