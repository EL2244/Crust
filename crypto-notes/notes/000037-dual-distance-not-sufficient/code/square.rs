//! The rank test on the addition table of the field with 64 elements.
//!
//! There is one equation for each cell (x, y). It adds three secret bits, which belong to the
//! row x, the column y and the symbol x + y. The program prints the rank of the syndrome matrix
//! after a given number of flips, and then for uniform bits.

const Q: usize = 64;
const CELLS: usize = Q * Q;
/// A multiplier has at most this degree along every row, column and symbol.
const DEGREE: usize = Q / 2 - 1;

/// The multiplication table of F_2[z]/(z^6 + z + 1). Addition is XOR.
struct Field([[u8; Q]; Q]);

impl Field {
    fn new() -> Self {
        let mut table = [[0; Q]; Q];
        for (a, row) in table.iter_mut().enumerate() {
            for b in 1..Q {
                let double = row[b / 2] << 1;
                let reduced = if double & 64 == 0 {
                    double
                } else {
                    double ^ 0b100_0011
                };
                row[b] = reduced ^ if b % 2 == 1 { a as u8 } else { 0 };
            }
        }
        Field(table)
    }

    fn mul(&self, a: u8, b: u8) -> u8 {
        self.0[a as usize][b as usize]
    }

    fn pow(&self, a: u8, n: usize) -> u8 {
        (0..n).fold(1, |p, _| self.mul(p, a))
    }

    /// Adds c times `source` to `target`.
    fn add_multiple(&self, target: &mut [u8], c: u8, source: &[u8]) {
        for (t, &s) in target.iter_mut().zip(source) {
            *t ^= self.mul(c, s);
        }
    }
}

/// The values at (x, y) of a basis of the multipliers: the monomials of degree at most DEGREE,
/// and (xy(x + y))^i times the monomials of degree exactly DEGREE - 2i.
fn vector(f: &Field, x: u8, y: u8) -> Vec<u8> {
    let monomials = |d: usize| (0..=d).map(move |j| f.mul(f.pow(x, j), f.pow(y, d - j)));
    let cubic = f.mul(f.mul(x, y), x ^ y);
    let mut u: Vec<u8> = (0..=DEGREE).flat_map(monomials).collect();
    for i in 1..=DEGREE / 2 {
        u.extend(monomials(DEGREE - 2 * i).map(|m| f.mul(f.pow(cubic, i), m)));
    }
    u
}

/// The sum of u u^T over the cells whose bit is 1.
fn syndrome(f: &Field, vectors: &[Vec<u8>], bits: &[bool]) -> Vec<Vec<u8>> {
    let n = vectors[0].len();
    let mut matrix = vec![vec![0; n]; n];
    for (u, _) in vectors.iter().zip(bits).filter(|(_, &bit)| bit) {
        let multiples: Vec<Vec<u8>> = (0..Q as u8)
            .map(|c| u.iter().map(|&a| f.mul(c, a)).collect())
            .collect();
        for (row, &c) in matrix.iter_mut().zip(u) {
            row.iter_mut()
                .zip(&multiples[c as usize])
                .for_each(|(a, b)| *a ^= b);
        }
    }
    matrix
}

fn rank(f: &Field, mut rows: Vec<Vec<u8>>) -> usize {
    let mut rank = 0;
    while let Some(row) = rows.pop() {
        if let Some(j) = row.iter().position(|&a| a != 0) {
            let inverse = f.pow(row[j], Q - 2);
            for other in &mut rows {
                let c = f.mul(other[j], inverse);
                f.add_multiple(&mut other[j..], c, &row[j..]);
            }
            rank += 1;
        }
    }
    rank
}

/// SplitMix64, so that the output is reproducible.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    fn bits(&mut self, n: usize) -> Vec<bool> {
        (0..n).map(|_| self.below(2) == 1).collect()
    }
}

/// The sums for a random secret, with exactly `flips` of them flipped.
fn noisy_sums(random: &mut Random, flips: usize) -> Vec<bool> {
    let (row, column, symbol) = (random.bits(Q), random.bits(Q), random.bits(Q));
    let mut bits: Vec<bool> = (0..CELLS)
        .map(|e| row[e / Q] ^ column[e % Q] ^ symbol[(e / Q) ^ (e % Q)])
        .collect();
    let mut unflipped: Vec<usize> = (0..CELLS).collect();
    for _ in 0..flips {
        let i = random.below(unflipped.len());
        bits[unflipped.swap_remove(i)] ^= true;
    }
    bits
}

fn main() {
    let f = Field::new();
    let vectors: Vec<_> = (0..CELLS)
        .map(|e| vector(&f, (e / Q) as u8, (e % Q) as u8))
        .collect();
    let test = |bits: Vec<bool>| rank(&f, syndrome(&f, &vectors, &bits));
    let mut random = Random(1);
    println!(
        "{} equations, {} variables, {} multipliers",
        CELLS,
        3 * Q,
        vectors[0].len()
    );
    println!("flips rank");
    for flips in (0..=CELLS * 5 / 16).step_by(Q) {
        println!("{} {}", flips, test(noisy_sums(&mut random, flips)));
    }
    println!("uniform {}", test(random.bits(CELLS)));
}
