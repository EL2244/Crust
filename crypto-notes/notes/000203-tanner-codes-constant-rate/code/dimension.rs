//! The dimension of the Tanner code on the projective line, for every local dimension k.
//!
//! Usage: dimension LOG2_Q M TWIST
//!
//! F has q = 2^LOG2_Q elements, K is its extension of degree M, and z generates K*. A codeword is
//! a function f on K and infinity such that, for every y in K, both f(y + t) and
//! f(z / (y + t^TWIST)) are polynomials of degree less than k in t. TWIST is a power of 2.
//!
//! Multiplying y by an element of F* preserves the code. So the code is the direct sum, over
//! 0 <= e < q - 1, of its subspaces with f(cy) = c^e f(y) for all c in F*. We find the dimension of
//! each by Gaussian elimination.

use std::iter::zip;

fn add(v: &mut [u8], w: &[u8]) {
    zip(v, w).for_each(|(a, b)| *a ^= b);
}

struct Fields {
    q: usize,
    exp: Vec<usize>,   // the powers of z, as polynomials over GF(2)
    log: Vec<usize>,
    cosets: usize,     // the index of F* in K*
    embed: Vec<usize>, // from F, with XOR on bytes as its addition, to K
    unit: Vec<u8>,     // unit[l] is z^(l * cosets), as an element of F
    mul: Vec<Vec<u8>>,
}

impl Fields {
    fn new(log2_q: usize, m: usize) -> Fields {
        let (q, size) = (1usize << log2_q, 1usize << (log2_q * m));
        let powers_modulo = |modulus: usize| {
            let times_z = |&y: &usize| Some((2 * y).min((2 * y) ^ modulus)).filter(|&y| y != 1);
            std::iter::successors(Some(1), times_z).collect::<Vec<_>>()
        };
        // The modulus is the first primitive polynomial of its degree.
        let exp = (size + 1..).step_by(2).map(powers_modulo).find(|p| p.len() == size - 1).unwrap();
        let mut log = vec![0; size];
        for (l, &y) in exp.iter().enumerate() {
            log[y] = l;
        }
        let cosets = (size - 1) / (q - 1);
        let embed: Vec<usize> = (0..q)
            .map(|a| (0..log2_q).filter(|i| a >> i & 1 == 1).fold(0, |y, i| y ^ exp[i * cosets]))
            .collect();
        let index = |a: usize| log[embed[a]] / cosets;
        let mut unit = vec![0; q - 1];
        for a in 1..q {
            unit[index(a)] = a as u8;
        }
        let product = |a, b| if a == 0 || b == 0 { 0 } else { unit[(index(a) + index(b)) % (q - 1)] };
        let mul = (0..q).map(|a| (0..q).map(|b| product(a, b)).collect()).collect();
        Fields { q, exp, log, cosets, embed, unit, mul }
    }

    fn pow(&self, t: usize, exponent: usize) -> usize {
        (0..exponent).fold(1, |p, _| self.mul[p][t] as usize)
    }

    /// Multiplies v by the element 2 of F, whose powers are the basis that the bits refer to.
    fn shift(&self, v: &mut [u8]) {
        let (top, overflow) = ((self.q / 2) as u8, self.mul[2][self.q / 2]);
        for a in v {
            *a = ((*a & !top) << 1) ^ if *a & top != 0 { overflow } else { 0 };
        }
    }

    /// A linear combination of vectors, by Horner's rule on the bits of the coefficients.
    fn combine(&self, length: usize, terms: &[(u8, &[u8])]) -> Vec<u8> {
        let mut sum = vec![0; length];
        for bit in (0..self.q.ilog2()).rev() {
            self.shift(&mut sum);
            terms.iter().filter(|(c, _)| c >> bit & 1 == 1).for_each(|(_, v)| add(&mut sum, v));
        }
        sum
    }

    /// The vectors (c / divisor) v, for all c in F.
    fn multiples(&self, v: &[u8], divisor: u8) -> Vec<Vec<u8>> {
        let mut step = self.combine(v.len(), &[(self.pow(divisor as usize, self.q - 2) as u8, v)]);
        let mut list = vec![vec![0; v.len()]];
        while list.len() < self.q {
            let half = list.len();
            list.extend_from_within(..);
            list[half..].iter_mut().for_each(|w| add(w, &step));
            self.shift(&mut step);
        }
        list
    }

    /// z / y, where None is infinity.
    fn z_over(&self, y: usize) -> Option<usize> {
        let order = self.exp.len();
        (y != 0).then(|| self.exp[(order + 1 - self.log[y]) % order])
    }
}

/// One vertex from each orbit of F* in each of the two parts, as the list of its q edges in the order of t.
fn vertices(f: &Fields, twist: usize) -> Vec<Vec<Option<usize>>> {
    let mut seen = vec![false; f.cosets];
    let mut list = vec![];
    for l in 0..f.cosets {
        if seen[l] {
            continue;
        }
        let y = f.exp[l];
        for &t in f.embed.iter().filter(|&&t| t != y) {
            seen[f.log[y ^ t] % f.cosets] = true;
        }
        list.push((0..f.q).map(|t| Some(y ^ f.embed[t])).collect());
        list.push((0..f.q).map(|t| f.z_over(y ^ f.embed[f.pow(t, twist)])).collect());
    }
    list
}

/// Adds the dimension of the subspace f(cy) = c^e f(y) to total[k], for each k.
fn add_eigenspace(f: &Fields, vertices: &[Vec<Option<usize>>], e: usize, total: &mut [usize]) {
    // The unknowns are f(z^l) for l < cosets, then f(0) and f(infinity), which vanish unless e = 0.
    let width = f.cosets + 2;
    let locate = |edge| match edge {
        Some(0) => (f.cosets, 1),
        None => (f.cosets + 1, 1),
        Some(y) => {
            let l: usize = f.log[y];
            (l % f.cosets, f.unit[l / f.cosets * e % (f.q - 1)] as usize)
        }
    };
    // forms[i] expresses unknown i in terms of the unknowns that are still free.
    let mut free = if e == 0 { width } else { f.cosets };
    let mut forms: Vec<Vec<u8>> = (0..width).map(|i| (0..free).map(|j| (i == j) as u8).collect()).collect();
    for k in (1..=f.q).rev() {
        total[k] += free;
        // A polynomial g of degree less than k has degree less than k - 1 if and only if the sum
        // of t^(q - k) g(t) over F is zero.
        let weights: Vec<usize> = (0..f.q).map(|t| f.pow(t, f.q - k)).collect();
        for vertex in vertices {
            let terms = zip(vertex, &weights).map(|(&edge, &weight)| {
                let (i, scale) = locate(edge);
                (f.mul[weight][scale], &forms[i][..])
            });
            let check = f.combine(free, &terms.collect::<Vec<_>>());
            let Some(pivot) = check.iter().rposition(|&c| c != 0) else { continue };
            let multiples = f.multiples(&check, check[pivot]);
            for form in &mut forms {
                let c = form[pivot] as usize;
                if c != 0 {
                    add(form, &multiples[c]);
                }
                form.swap_remove(pivot);
            }
            free -= 1;
        }
    }
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let [log2_q, m, twist] = args[..] else { panic!("usage: dimension LOG2_Q M TWIST") };
    assert!((2..=8).contains(&log2_q) && m >= 2 && twist.is_power_of_two());
    let f = Fields::new(log2_q, m);
    let vertices = vertices(&f, twist);
    let mut total = vec![0; f.q + 1];
    for e in 0..f.q - 1 {
        add_eigenspace(&f, &vertices, e, &mut total);
    }
    println!("q = {}, length {}, twist {}", f.q, f.exp.len() + 2, twist);
    println!("  k dimension");
    for k in 1..=f.q {
        println!("{k:3} {:9}", total[k]);
    }
}
