//! Evaluates a codeword on the cover, as in the proof of the rate theorem, for two random matrices
//! of square zero, and measures its degree around random vertices of both parts.
//!
//! The field has 16 elements. The polynomial phi is a product of random affine forms in the first
//! row of a matrix, so an edge is given by that row and a point of the plane.

use std::collections::BTreeMap;

const N: usize = 8; // the size of the matrices
type Matrix = [[u8; N]; N];
type Row = [u8; N];

struct Field {
    q: usize,
    mul: Vec<Vec<u8>>,
    seed: u64,
}

impl Field {
    fn new(q: usize, modulus: usize) -> Field {
        let product = |a: usize, b: usize| {
            (0..8).rev().fold(0, |p: usize, i| (2 * p).min((2 * p) ^ modulus) ^ (a * (b >> i & 1))) as u8
        };
        Field { q, mul: (0..q).map(|a| (0..q).map(|b| product(a, b)).collect()).collect(), seed: 1 }
    }
    fn times(&self, a: u8, b: u8) -> u8 {
        self.mul[a as usize][b as usize]
    }
    fn pow(&self, a: u8, exponent: usize) -> u8 {
        (0..exponent).fold(1, |p, _| self.times(p, a))
    }
    fn dot(&self, v: &Row, w: &Row) -> u8 {
        (0..N).fold(0, |s, i| s ^ self.times(v[i], w[i]))
    }
    fn apply(&self, v: &Row, m: &Matrix) -> Row {
        std::array::from_fn(|j| self.dot(v, &m.map(|row| row[j])))
    }
    /// Draws from the linear congruential generator of Knuth's MMIX.
    fn random_row(&mut self) -> Row {
        std::array::from_fn(|_| {
            self.seed = self.seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((self.seed >> 40) as usize % self.q) as u8
        })
    }
    /// A matrix of square zero and rank N / 2, conjugated by random elementary matrices.
    fn random_square_zero(&mut self) -> Matrix {
        let mut m: Matrix = std::array::from_fn(|i| std::array::from_fn(|j| (j == i + N / 2) as u8));
        for (i, j) in (0..2 * N * N).map(|n| (n / N % N, n % N)).filter(|(i, j)| i != j) {
            let c = self.random_row()[0];
            (0..N).for_each(|k| m[i][k] ^= self.times(c, m[j][k]));
            (0..N).for_each(|k| m[k][j] ^= self.times(c, m[k][i]));
        }
        assert!(m.iter().all(|row| self.apply(row, &m) == [0; N]));
        m
    }
    /// The degree of the function t -> values[t].
    fn degree(&self, values: &[u8]) -> usize {
        let sum = |e| (0..self.q).fold(0, |s, t| s ^ self.times(values[t], self.pow(t as u8, e)));
        (1..self.q).rev().find(|d| sum(self.q - 1 - d) != 0).unwrap_or(0)
    }
}

/// A power series modulo the P-th powers of the variables. The exponents of a monomial are packed
/// into an integer, 16 bits each.
type Series<T> = BTreeMap<u64, T>;

fn exponent(monomial: u64, j: usize) -> usize {
    (monomial >> (16 * j)) as u16 as usize
}

/// The value of the codeword at the edge (g, a), where v is the first row of g.
fn codeword(f: &Field, ns: &[Matrix], r: &[usize], p: usize, phi: &[(Row, u8)], v: Row, a: &Row) -> u8 {
    let s = ns.len();
    let kept = |monomial| (0..s).all(|j| exponent(monomial, j) < p);
    // v W, where W = ... B(x^q) B(x) and B(x) is the product of the u_j(x_j - x_j^q).
    let mut vw: Series<Row> = Series::from([(0, v)]);
    for scale in (0..p.ilog(f.q)).rev().map(|k| f.q.pow(k)) {
        for j in 0..s {
            for (monomial, row) in vw.clone() {
                let moved = f.apply(&row, &ns[j]);
                for power in [scale * r[j], scale * r[j] * f.q] {
                    let product = monomial + ((power as u64) << (16 * j));
                    if kept(product) {
                        let entry = vw.entry(product).or_default();
                        (0..N).for_each(|k| entry[k] ^= moved[k]);
                    }
                }
            }
        }
    }
    // phi(g W), evaluated at -a, which is a in characteristic 2.
    let mut series: Series<u8> = Series::from([(0, 1)]);
    for (form, constant) in phi {
        let mut next = Series::new();
        for (&m, row) in &vw {
            let c = f.dot(row, form) ^ if m == 0 { *constant } else { 0 };
            for (&n, &d) in series.iter().filter(|(&n, _)| kept(m + n)) {
                *next.entry(m + n).or_default() ^= f.times(c, d);
            }
        }
        series = next;
    }
    series.iter().fold(0, |sum, (&m, &c)| sum ^ (0..s).fold(c, |c, j| f.times(c, f.pow(a[j], exponent(m, j)))))
}

fn main() {
    let (h, p, forms) = (4, 256, 15);
    let mut f = Field::new(h * h, 0x13);
    let r = [h, 1];
    let ns = [f.random_square_zero(), f.random_square_zero()];
    let phi: Vec<(Row, u8)> = (0..forms).map(|_| (f.random_row(), f.random_row()[0])).collect();
    println!("q = {}, P = {p}, offset {}", f.q, 2 * h);
    println!("part  degree of phi  degree of codeword");
    for i in [0, 0, 1, 1] {
        let (v, mut a) = (f.random_row(), f.random_row());
        let direction = f.apply(&v, &ns[i]);
        let (mut before, mut after) = (vec![], vec![]);
        for t in 0..f.q as u8 {
            let vt: Row = std::array::from_fn(|k| v[k] ^ f.times(f.pow(t, r[i]), direction[k]));
            a[i] = t;
            before.push(phi.iter().fold(1, |p, (form, c)| f.times(p, f.dot(&vt, form) ^ c)));
            after.push(codeword(&f, &ns, &r, p, &phi, vt, &a));
        }
        assert_eq!(codeword(&f, &ns, &r, p, &phi, v, &[0; N]), before[0]);
        assert!(f.degree(&after) <= 2 * h);
        println!("{:4} {:14} {:19}", i + 1, f.degree(&before), f.degree(&after));
    }
}
