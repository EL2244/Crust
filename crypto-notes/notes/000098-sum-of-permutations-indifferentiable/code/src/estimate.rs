//! The paper's procedure Est: an unbiased estimate of one weight, in constant expected time.
//!
//! The unknowns s are defined by alpha(v) = 1 - 5 theta s_v for an unused output v,
//! and h(z) = 1 + 2.5 theta s_z.

use crate::rng::Rng;
use crate::worlds::{Table, Weights, P, Q};

#[derive(Clone, Copy, Debug)]
pub enum Unknown {
    /// A side and an unused output on that side.
    Output(usize, usize),
    Sum(usize),
}
use Unknown::{Output, Sum};

/// A polynomial in the unknowns, as a list of monomials.
struct Poly(Vec<(f64, Vec<Unknown>)>);

impl std::ops::Add for Poly {
    type Output = Poly;
    fn add(mut self, other: Poly) -> Poly {
        self.0.extend(other.0);
        self
    }
}

impl std::ops::Mul for Poly {
    type Output = Poly;
    fn mul(self, other: Poly) -> Poly {
        let mut product = Vec::new();
        for (c, left) in &self.0 {
            for (d, right) in &other.0 {
                product.push((c * d, [&left[..], &right[..]].concat()));
            }
        }
        Poly(product)
    }
}

/// The equation for an unknown is an average of polynomials. This draws one of them.
fn draw_polynomial(table: &Table, unknown: Unknown, rng: &mut Rng) -> Poly {
    let theta = table.theta();
    let constant = |c: f64| Poly(vec![(c, vec![])]);
    let s = |c: f64, i: Unknown| match i {
        Output(side, y) if table.used(side, y) => Poly(vec![]),
        _ => Poly(vec![(c, vec![i])]),
    };
    let used = |side, y| table.used(side, y) as u8 as f64;
    let alpha = |side, y| constant(1.0 - used(side, y)) + s(-5.0 * theta, Output(side, y));
    let h = |z| constant(1.0) + s(2.5 * theta, Sum(z));

    let pair = table.pairs[rng.below(table.pairs.len())];
    match unknown {
        Sum(z) => {
            let (side, a) = (rng.below(2), rng.below(table.size));
            let partner = pair[1 - side] ^ z;
            let bracket = constant(2.0 - used(side, partner))
                + s(-10.0 * theta, Output(side, partner))
                + s(-25.0 * theta, Output(P, a)) * s(1.0, Output(Q, a ^ z));
            constant(0.4) * h(z) * bracket
        }
        Output(side, y) => {
            let (z, table_sum) = (rng.below(table.size), pair[P] ^ pair[Q]);
            let bracket = s(2.5, Sum(z)) * alpha(1 - side, y ^ z)
                + constant(-1.0) * (constant(1.0) + h(table_sum) * alpha(1 - side, y ^ table_sum));
            constant(0.2) * alpha(side, y) * bracket
        }
    }
}

/// The weights as the paper's simulator sees them.
#[derive(Default)]
pub struct Estimated {
    pub calls: usize,
}

impl Estimated {
    /// Returns -1, 0 or 1, with mean equal to the unknown.
    pub fn est(&mut self, table: &Table, unknown: Unknown, rng: &mut Rng) -> f64 {
        self.calls += 1;
        if table.pairs.is_empty() {
            return 0.0;
        }
        let mut left = rng.unit();
        for (c, factors) in draw_polynomial(table, unknown, rng).0 {
            left -= c.abs();
            if left < 0.0 {
                return factors.iter().fold(c.signum(), |p, &i| p * self.est(table, i, rng));
            }
        }
        0.0
    }
}

impl Weights for Estimated {
    fn prepare(&mut self, table: &Table) -> f64 {
        assert!(table.theta() <= 1.0 / 128.0, "the table is too full");
        1.1
    }
    fn alpha(&mut self, table: &Table, side: usize, y: usize, rng: &mut Rng) -> f64 {
        if table.used(side, y) {
            return 0.0;
        }
        1.0 - 5.0 * table.theta() * self.est(table, Output(side, y), rng)
    }
    fn h(&mut self, table: &Table, z: usize, rng: &mut Rng) -> f64 {
        1.0 + 2.5 * table.theta() * self.est(table, Sum(z), rng)
    }
}
