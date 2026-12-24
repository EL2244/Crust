// The degree fall of the Kipnis-Shamir system with a left and a right kernel vector.
// Build: rustc --edition 2021 -O both_kernels.rs      Run: ./both_kernels M K r [seed]
//
// The identity in the paper writes a polynomial P of degree 5 as a sum of multiples of the equations
// of degree 6. If P were also a sum of multiples of degree 5, then its part of degree (2, 2, 1) in
// (x, y, z) would lie in the ideal of the bilinear parts of the equations, modulo the squares of the
// variables. This program tests that on random M x M matrices T_1, ..., T_K.

struct Random(u64);
impl Random {
    fn bit(&mut self) -> bool { // SplitMix64
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        (z ^ z >> 31) & 1 == 1
    }
}

// A row space in echelon form: rows[c] is the row whose first 1 is in column c.
struct Span { rows: Vec<Option<Vec<u64>>>, rank: usize }
impl Span {
    // Adds the row, and returns whether it was outside the span.
    fn insert(&mut self, mut row: Vec<u64>) -> bool {
        for word in 0..row.len() {
            while row[word] != 0 {
                let c = 64 * word + row[word].trailing_zeros() as usize;
                match &self.rows[c] {
                    Some(pivot) => for (a, b) in row[word..].iter_mut().zip(&pivot[word..]) { *a ^= b; },
                    None => { self.rows[c] = Some(row); self.rank += 1; return true; }
                }
            }
        }
        false
    }
}

fn pair(a: usize, b: usize) -> usize { a.max(b) * (a.max(b) - 1) / 2 + a.min(b) }

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (m, k, r) = (args[0], args[1], args[2]);
    assert!(r < m);
    let mut random = Random(*args.get(3).unwrap_or(&1) as u64);
    // entry[i][j] lists the variables x in the linear part of the entry (i, j) of T(x).
    let entry: Vec<Vec<Vec<usize>>> =
        (0..m).map(|_| (0..m).map(|_| (0..k).filter(|_| random.bit()).collect()).collect()).collect();

    let (x_pairs, y_pairs) = (k * (k - 1) / 2, r * (r - 1) / 2);
    let columns = r * y_pairs * x_pairs;
    let zero = || vec![0u64; columns.div_ceil(64)];
    let add = |row: &mut [u64], x: usize, x2: usize, y: usize, y2: usize, z: usize| if x != x2 && y != y2 {
        let c = (z * y_pairs + pair(y, y2)) * x_pairs + pair(x, x2);
        row[c / 64] ^= 1 << (c % 64);
    };

    let mut span = Span { rows: vec![None; columns], rank: 0 };
    for z in 0..r { for y in 0..r { for x in 0..k { for i in 0..m { // x y z g_i
        let mut row = zero();
        for j in 0..r { for &x2 in &entry[i][j] { add(&mut row, x, x2, y, j, z); } }
        span.insert(row);
    }}}}
    for y in 0..r { for y2 in 0..y { for x in 0..k { for j in 0..m { // x y y' f_j
        let mut row = zero();
        for i in 0..r { for &x2 in &entry[i][j] { add(&mut row, x, x2, y, y2, i); } }
        span.insert(row);
    }}}}

    let mut p = zero();
    for i in 0..r { for j in 0..r { for j2 in 0..j {
        for &x in &entry[i][j] { for &x2 in &entry[i][j2] { add(&mut p, x, x2, j, j2, i); } }
    }}}
    let rank = span.rank;
    let verdict = if span.insert(p) { "P is a degree fall" } else { "inconclusive" };
    println!("M {m} K {k} r {r}: rank {rank} of {columns}; {verdict}");
}
