// Checks the numerical condition in the proof of Theorem 9.2, the concrete bound for degree falls.
// Build: rustc --edition 2021 -O regularity.rs      Run: ./regularity r theta s   (delta = 2^-s)
// It prints PASS if fewer than 2^16 cases of the sufficient condition for Reg imply all the
// properties that the proof requires. The condition is sufficient, so FAIL proves nothing.
const M: i64 = 9764;
const K: i64 = 1176;
const SAFE: f64 = 0.001; // covers the rounding errors of the logarithms

fn lg_binom(n: i64, a: i64) -> f64 { (0..a).map(|i| ((n - i) as f64 / (i + 1) as f64).log2()).sum() }
fn lg_binom_sum(n: i64, a: i64) -> f64 {
    let (mut sum, mut term) = (0.0f64, 1.0f64);
    for i in 0..=a.min(n) { sum += term; term *= (n - i) as f64 / (i + 1) as f64; }
    assert!(sum.is_finite());
    sum.log2()
}

// True only if mu_a(d, b, n) >= q_a. The entries mu[i][c] are lower bounds for mu_j(c, i, u) when
// u >= start[i]; we use that mu_j does not increase with i, and hence does not decrease with u.
fn recursion(a: i64, b: usize, l: usize, n: i64, marked: i64, d: usize, q: i64) -> bool {
    let mut start: Vec<i64> = (0..=b).map(|i| if i + l > b { marked } else { 0 }).collect();
    for j in 1..=a {
        let q_j = q + j.ilog2() as i64;
        let mut mu = vec![vec![0i64; d + 1]; b + 1];
        mu[0].fill(q_j);
        let mut next = vec![n + 1; b + 1];
        for u in 1..=n { for i in (1..=b).rev() { if u > start[i] && next[b] > n {
            for c in 1..=d {
                let mut h = 0;
                while h < c && mu[i - 1][c - h - 1] > mu[i][c] + h as i64 { h += 1; }
                mu[i][c] += h as i64;
            }
            if mu[i][d] >= q_j { next[i] = next[i].min(u); }
        }}}
        start = next;
    }
    start[b] <= n
}

// last[a][b] is at least the largest w with (a, b) in D(w), and -1 stands for 'none'.
struct Test { r: i64, theta: i64, s: i64, cases: i64, last: Vec<Vec<i64>> }
impl Test {
    // Reg(k, a; l, b) for all choices with m >= K - w, m' >= K - x, n >= r - w, n' >= r - y.
    // An empty rectangle is tested with k <= a and l <= b, so that the result also holds for
    // every smaller down-set.
    fn reg(&mut self, w: i64, x: i64, y: i64, k: i64, a: i64, l: i64, b: i64) -> bool {
        if a == 0 || b == 0 { return true; }
        let (r, k, l) = (self.r, k.min(a), l.min(b));
        let (x, y) = (if k > 0 { x.max(w) } else { w }, if l > 0 { y.max(w) } else { w });
        let lg_choices = lg_binom(K, x) + lg_binom(x, w) + lg_binom(r, y) + lg_binom(y, w);
        let lg_r = ((3 * (k + 1) * (l + 1)) as f64).log2() + lg_binom_sum(K - w, a)
            + b as f64 * ((r - w + 1) as f64).log2();
        let forms = M + self.s + 16 + (lg_choices + lg_r + SAFE).ceil() as i64; // M'
        assert!(forms < (K - w) * (r - w));
        let p = ((2 * K * (a - 1) / b) as f64).sqrt().max(8.0) as i64;
        let d = ((K - w) / (p + a - 1)).min((K - x) / (p + k - 1));
        let ok = recursion(a, b as usize, l as usize, r - w, y - w, d as usize, (forms + p - 1) / p);
        self.cases += ok as i64;
        ok
    }
    // Reg(0, a; 0, b) holds, and (a, b) is good for D(w') whenever (K - m', r - n') lies in the
    // square with corner (x0, y0) and the given side, and has sum at most w' < theta.
    fn good(&mut self, a: i64, b: i64, x0: i64, y0: i64, side: i64) -> bool {
        if x0 + y0 >= self.theta { return true; }
        let w = self.last[a as usize][b as usize] + 1;
        let (x, y) = ((x0 + side).min(self.theta - y0) - 1, (y0 + side).min(self.theta - x0) - 1);
        let inside = |i: i64, j: i64| self.last[i as usize][j as usize] >= x0 + y0; // contains D(w')
        let column: Vec<i64> = (0..=a).map(|i| (0..=b).filter(|&j| inside(i, j)).count() as i64).collect();
        let row: Vec<i64> = (0..=b).map(|j| (0..=a).filter(|&i| inside(i, j)).count() as i64).collect();
        for k in 0..=a {
            let l = column[k as usize];
            if self.reg(w, x, y, k, a, l, b) && (0..l).all(|j| self.reg(w, x, y, row[j as usize], a, j, j)) {
                return true;
            }
            if !self.reg(w, x, y, k, k, l, b) { break; }
        }
        let half = side / 2;
        half > 0 && (0..4).all(|e| self.good(a, b, x0 + e / 2 * half, y0 + e % 2 * half, half))
    }
}

fn main() {
    let args: Vec<i64> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let [r, theta, s] = args[..] else { panic!("usage: r theta s") };
    let in_d = |w: i64, a: i64, b: i64| a + b <= 1
        || w as f64 + 2.0 * (lg_binom_sum(K - w, a) + lg_binom_sum(r - w, b)) < theta as f64 + SAFE;
    let last: Vec<Vec<i64>> = (0..32).map(|a| (0..32)
        .map(|b| (0..theta).rev().find(|&w| in_d(w, a, b)).unwrap_or(-1)).collect()).collect();
    assert!(theta <= 256 && last[31][0] < 0 && last[0][31] < 0);
    let mut test = Test { r, theta, s, cases: 0, last };
    let pass = test.reg(theta, 0, 0, 0, 1, 0, 1)
        && (1..32).all(|a| (1..32).all(|b| test.last[a as usize][b as usize] < 0 || test.good(a, b, 0, 0, 256)))
        && test.cases < 1 << 16;
    println!("r {r} theta {theta} delta 2^-{s}: {}", if pass { "PASS" } else { "FAIL" });
}
