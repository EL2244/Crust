//! Verifies that an S-box and a matrix form an admissible pair (Definition 9.3).
//! Section 16 of the paper describes the tests.
//! A pair that passes is admissible. A pair that does not pass may still be admissible.
//!
//!   check pair MODULUS SBOX MATRIX     tests one pair
//!   check sample MODULUS A COUNT SEED  tests uniform S-boxes with uniform A x A MDS matrices
//!
//! MODULUS is the polynomial of the field in hexadecimal (13 is x^4 + x + 1). SBOX and MATRIX (row
//! by row) are hexadecimal words separated by commas. A, COUNT and SEED are decimal.

type Words = Vec<usize>;
const TESTS: [&str; 5] = ["Non-reciprocal", "Non-affine", "Alternating", "Planes", "Zero-sum"];

/// The generator SplitMix64.
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

/// The multiplication table of the field F_2[X]/(modulus).
fn field(modulus: usize) -> Vec<Words> {
    let b = modulus.ilog2();
    let double = |x: usize| (x << 1) ^ ((x >> (b - 1)) * modulus);
    let times = |x: usize, y: usize| (0..b).rev().fold(0, |z, i| double(z) ^ (((y >> i) & 1) * x));
    let mul: Vec<Words> = (0..1 << b).map(|x| (0..1 << b).map(|y| times(x, y)).collect()).collect();
    assert!(b >= 3 && mul[1..].iter().all(|row| row.contains(&1)), "bad modulus");
    mul
}

/// The ports 0..a are the inputs and a..2a the outputs. Sets of ports are bit masks.
fn ports(set: usize) -> impl Iterator<Item = usize> {
    (0..32).filter(move |p| (set >> p) & 1 == 1)
}

/// All sets of `a` ports.
fn sets(a: usize) -> impl Iterator<Item = usize> {
    (0..1usize << (2 * a)).filter(move |set| set.count_ones() as usize == a)
}

/// For each set of `a` ports and each p in it, the codeword that is 1 at p and 0 on the rest of
/// the set. These codewords exist if and only if the matrix is MDS.
fn codewords(mul: &[Words], a: usize, m: &[usize]) -> Option<Vec<Vec<Words>>> {
    let entry = |j: usize, q: usize| if q < a { (q == j) as usize } else { m[(q - a) * a + j] };
    let mut rows: Vec<Words> = (0..a).map(|j| (0..2 * a).map(|q| entry(j, q)).collect()).collect();
    let mut unit = vec![vec![vec![]; 2 * a]; 1 << (2 * a)];
    for set in sets(a) {
        for (i, p) in ports(set).enumerate() {
            let pivot = (i..a).find(|&j| rows[j][p] != 0)?;
            rows.swap(i, pivot);
            let inverse = mul[rows[i][p]].iter().position(|&x| x == 1)?;
            rows[i] = rows[i].iter().map(|&x| mul[inverse][x]).collect();
            for j in (0..a).filter(|&j| j != i) {
                rows[j] = (0..2 * a).map(|q| rows[j][q] ^ mul[rows[j][p]][rows[i][q]]).collect();
            }
        }
        ports(set).zip(&rows).for_each(|(p, row)| unit[set][p] = row.clone());
    }
    Some(unit)
}

struct Pair<'a> {
    a: usize,
    /// The size of the field, N in the paper.
    n: usize,
    mul: &'a [Words],
    unit: Vec<Vec<Words>>,
    /// The inverse of the S-box and the S-box; sbox[q / a] is the map S_q.
    sbox: [Words; 2],
}

impl Pair<'_> {
    fn non_reciprocal(&self) -> bool {
        let (a, inputs) = (self.a, (1 << self.a) - 1);
        let (m, inverse) = (&self.unit[inputs], &self.unit[inputs << a]);
        (0..a).any(|j| (a..2 * a).any(|i| self.mul[m[j][i]][inverse[i][j]] != 1))
    }

    fn conjugate(&self, d: usize, x: usize) -> usize {
        self.sbox[1][self.sbox[0][x] ^ d]
    }

    fn non_affine(&self) -> bool {
        (1..self.n).all(|d| {
            let f = |x| self.conjugate(d, x);
            (0..self.n).any(|x| (0..x).any(|y| f(0) ^ f(x) ^ f(y) != f(x ^ y)))
        })
    }

    /// Looks for a group element with a cycle of prime length l, n/2 < l <= n - 3.
    fn alternating(&self) -> bool {
        let (n, mut rng) = (self.n, Rng(0));
        let mut g: Words = (0..n).collect();
        (0..10_000).any(|_| {
            let (d, e) = (rng.below(n), rng.below(n));
            g.iter_mut().for_each(|x| *x = self.conjugate(d, *x) ^ e);
            let l = std::iter::successors(Some(g[0]), |&x| (x != 0).then_some(g[x])).count();
            n / 2 < l && l + 3 <= n && (2..l).all(|i| l % i != 0)
        })
    }

    /// Computes the sets V_p and tells whether they contain all subspaces of dimension 2.
    /// known[p][n * x + y] says that the span of x and y is in V_p. The port `far` is q'.
    fn planes(&self) -> bool {
        let (a, n, mul) = (self.a, self.n, self.mul);
        let spans = || (0..n * n).map(|i| (i / n, i % n));
        let images = self.sbox.each_ref().map(|s| {
            let list = |(x, y): (usize, usize)| {
                let cosets = (0..n).filter(|&v| s[v] ^ s[v ^ x] == s[v ^ y] ^ s[v ^ x ^ y]);
                cosets.map(|v| n * (s[v] ^ s[v ^ x]) + (s[v] ^ s[v ^ y])).collect()
            };
            spans().map(list).collect::<Vec<Words>>()
        });
        let mut factors = vec![vec![vec![]; 2 * a]; 2 * a];
        for set in sets(a) {
            let rest = (1 << (2 * a)) - 1 - set;
            for (p, q) in ports(set).flat_map(|p| ports(rest).map(move |q| (p, q))) {
                let other = rest - (1 << q) + (1 << p);
                factors[p][q].push((self.unit[set][p][q], self.unit[other][p][q]));
            }
        }
        let lines: Vec<bool> = spans().map(|(x, y)| x == 0 || y == 0 || x == y).collect();
        let mut known = vec![lines; 2 * a];
        loop {
            let old = known.clone();
            let hits = |far: usize| -> Vec<bool> {
                images[1 - far / a].iter().map(|list| list.iter().any(|&i| old[far][i])).collect()
            };
            let hits: Vec<_> = (0..2 * a).map(hits).collect();
            for (p, (x, y)) in (0..2 * a).flat_map(|p| spans().map(move |span| (p, span))) {
                let step = |q: usize, far: usize| {
                    [(x, y), (x, x ^ y), (y, x ^ y)].iter().any(|&(x, y)| {
                        factors[p][q].iter().any(|&(l, m)| hits[far][n * mul[x][l] + mul[y][m]])
                    })
                };
                let exit = |q: usize| (0..2 * a).all(|far| far / a == q / a || step(q, far));
                known[p][n * x + y] = old[p][n * x + y] || (0..2 * a).any(exit);
            }
            if known == old {
                return known.iter().flatten().all(|&member| member);
            }
        }
    }

    /// Removes from the list each delta for which the sets sum_q lambda_q P_q(A, B, delta) cover
    /// the field, and tells whether the list is then empty. The set consists of p and I. On it,
    /// A is alpha at the first port of I, B is beta at the second, and both are 0 elsewhere.
    fn cover(&self, set: usize, p: usize, list: &mut Words) -> bool {
        let (a, n, mul, unit) = (self.a, self.n, self.mul, &self.unit[set]);
        let rest = (1 << (2 * a)) - 1 - set;
        let others: Words = ports(set - (1 << p)).collect();
        let (mut seen, mut count) = (vec![false; n * n], vec![0; n]);
        let mut terms = vec![vec![]; n];
        (1..n).flat_map(|alpha| (1..n).map(move |beta| (alpha, beta))).any(|(alpha, beta)| {
            let mut sums: Vec<(usize, usize)> = list.iter().map(|&delta| (delta, 0)).collect();
            for q in ports(rest) {
                let (x, y) = (mul[alpha][unit[others[0]][q]], mul[beta][unit[others[1]][q]]);
                let (s, inverse) = (&self.sbox[q / a], &self.sbox[1 - q / a]);
                let (lambda, factor) = (&mul[self.unit[rest][q][p]], &mul[unit[p][q]]);
                terms.iter_mut().for_each(Vec::clear);
                for v in 0..n {
                    // S_q has the sum 0 on v, v + x, v + y, v + x + y + d for exactly one d.
                    let d = inverse[s[v] ^ s[v ^ x] ^ s[v ^ y]] ^ v ^ x ^ y;
                    terms[d].push(lambda[v]);
                }
                let extend = |(delta, sum): (usize, usize)| {
                    terms[factor[delta]].iter().map(move |term| (delta, sum ^ term))
                };
                sums = sums.into_iter().flat_map(extend).collect();
            }
            for (delta, sum) in sums {
                count[delta] += !std::mem::replace(&mut seen[n * delta + sum], true) as usize;
            }
            list.retain(|&delta| count[delta] < n);
            list.is_empty()
        })
    }

    fn zero_sum(&self) -> bool {
        (0..2 * self.a).all(|p| {
            let mut list = (1..self.n).collect();
            sets(self.a).any(|set| (set >> p) & 1 == 1 && self.cover(set, p, &mut list))
        })
    }
}

/// The results of the five tests, or None if the matrix is not MDS.
fn check(mul: &[Words], s: &[usize], m: &[usize]) -> Option<[bool; 5]> {
    let (n, a) = (mul.len(), m.len().isqrt());
    assert!(s.len() == n && a >= 3 && a * a == m.len() && m.iter().all(|&x| x < n), "bad input");
    let unit = codewords(mul, a, m)?;
    let inverse = (0..n).map(|y| s.iter().position(|&x| x == y).expect("not a permutation"));
    let p = Pair { a, n, mul, unit, sbox: [inverse.collect(), s.to_vec()] };
    Some([p.non_reciprocal(), p.non_affine(), p.alternating(), p.planes(), p.zero_sum()])
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let hex = |x: &str| usize::from_str_radix(x, 16).expect("not a hexadecimal number");
    let list = |x: &str| x.split(',').map(hex).collect::<Words>();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["pair", modulus, s, m] => match check(&field(hex(modulus)), &list(s), &list(m)) {
            Some(results) => TESTS.iter().zip(results).for_each(|(t, ok)| println!("{t}: {ok}")),
            None => println!("the matrix is not MDS"),
        },
        ["sample", modulus, a, count, seed] => {
            let [a, count, seed] = [a, count, seed].map(|x| x.parse().expect("not a number"));
            let (mul, mut rng) = (field(hex(modulus)), Rng(seed as u64));
            let (n, mut passed, mut missed) = (mul.len(), 0, [0; 5]);
            for _ in 0..count {
                let mut s: Words = (0..n).collect();
                (1..n).for_each(|i| s.swap(i, rng.below(i + 1)));
                let matrix = |_| (0..a * a).map(|_| rng.below(n)).collect::<Words>();
                let results = (0..10_000_000).map(matrix).find_map(|m| check(&mul, &s, &m));
                let results = results.expect("no MDS matrix found");
                match results.iter().position(|&ok| !ok) {
                    Some(test) => missed[test] += 1,
                    None => passed += 1,
                }
            }
            print!("w = {}, a = {a}: {passed} of {count} pass; first failed test:", n.ilog2());
            TESTS.iter().zip(missed).for_each(|(test, m)| print!(" {test} {m}"));
            println!();
        }
        _ => {
            eprintln!("usage: check pair MODULUS SBOX MATRIX | check sample MODULUS A COUNT SEED");
            std::process::exit(2)
        }
    }
}
