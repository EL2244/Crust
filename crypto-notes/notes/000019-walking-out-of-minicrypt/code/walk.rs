//! The walk on codes at a toy size, over a prime field below 256. See README.md.
//! Rows are 0..k-1, columns 0..n-1 and rounds 0..L, with L = k.
//! usage: walk [q n lambda sessions seed [fault]]

/// A seeded generator (xoshiro256**, started by SplitMix64), so that the output is reproducible. It is not cryptographic.
struct Rng([u64; 4]);
impl Rng {
    fn new(seed: u64, stream: u64) -> Rng {
        let mut z = seed.wrapping_mul(0x9e3779b97f4a7c15) ^ stream.wrapping_mul(0xd1342543de82ef95);
        let mut s = [0u64; 4];
        for w in s.iter_mut() {
            z = z.wrapping_add(0x9e3779b97f4a7c15);
            let a = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            let b = (a ^ (a >> 27)).wrapping_mul(0x94d049bb133111eb);
            *w = b ^ (b >> 31);
        }
        Rng(s)
    }

    fn next(&mut self) -> u64 {
        let [a, b, c, d] = self.0;
        self.0 = [a ^ b ^ d, a ^ b ^ c, a ^ c ^ (b << 17), (b ^ d).rotate_left(45)];
        b.wrapping_mul(5).rotate_left(7).wrapping_mul(9)
    }

    /// Uniform in 0..m, by rejection.
    fn below(&mut self, m: usize) -> usize {
        let m = m as u64;
        let lim = u64::MAX - u64::MAX % m;
        loop {
            let r = self.next();
            if r < lim {
                return (r % m) as usize;
            }
        }
    }
}

struct Params {
    q: usize,
    n: usize,
    k: usize,
    runs: usize,
    moves: usize,
    inv: Vec<usize>,
    fault: bool,
}
type Code = Vec<u8>; // k x n, row-major
#[derive(Clone)]
struct Mask {
    pi: Vec<usize>,
    gamma: Vec<usize>,
}

impl Params {
    /// Canonical name: reduced row echelon form of a full-rank matrix.
    fn rref(&self, mut m: Code) -> Code {
        let (q, n, k) = (self.q, self.n, self.k);
        let mut c = 0;
        for r in 0..k {
            let p = loop {
                if let Some(p) = (r..k).find(|&i| m[i * n + c] != 0) {
                    break p;
                }
                c += 1;
            };
            for j in 0..n {
                m.swap(r * n + j, p * n + j);
            }
            let f = self.inv[m[r * n + c] as usize];
            for j in 0..n {
                m[r * n + j] = (m[r * n + j] as usize * f % q) as u8;
            }
            for i in (0..k).filter(|&i| i != r) {
                let f = q - m[i * n + c] as usize;
                for j in 0..n {
                    m[i * n + j] = ((m[i * n + j] as usize + f * m[r * n + j] as usize) % q) as u8;
                }
            }
        }
        m
    }

    fn mask(&self, rng: &mut Rng) -> Mask {
        let mut pi: Vec<usize> = (0..self.n).collect();
        for i in (1..self.n).rev() {
            let j = rng.below(i + 1);
            pi.swap(i, j);
        }
        Mask {
            pi,
            gamma: (0..self.n).map(|_| 1 + rng.below(self.q - 1)).collect(),
        }
    }

    /// x.g: column j of the result is gamma_j times column pi(j) of x.
    fn act(&self, x: &Code, g: &Mask) -> Code {
        let n = self.n;
        self.rref(
            (0..self.k * n)
                .map(|e| (x[e - e % n + g.pi[e % n]] as usize * g.gamma[e % n] % self.q) as u8)
                .collect(),
        )
    }

    /// The mask m with x.m = (x.g).h
    fn compose(&self, g: &Mask, h: &Mask) -> Mask {
        Mask {
            pi: h.pi.iter().map(|&j| g.pi[j]).collect(),
            gamma: (0..self.n)
                .map(|j| h.gamma[j] * g.gamma[h.pi[j]] % self.q)
                .collect(),
        }
    }

    /// Move 0 is "stay"; move 1 + (i n + j) q + c subtracts c times column i from column j.
    fn apply_move(&self, x: &Code, u: usize) -> Code {
        let mut y = x.clone();
        if u == 0 {
            return y;
        }
        let (q, n) = (self.q, self.n);
        let (i, j, c) = ((u - 1) / q / n, (u - 1) / q % n, (u - 1) % q);
        if i != j {
            for r in 0..self.k {
                y[r * n + j] =
                    ((y[r * n + j] as usize + (q - c) * y[r * n + i] as usize) % q) as u8;
            }
        }
        y
    }

    /// The stair x_t: the base code with the first t entries of its last column set to zero.
    fn stair(&self, base: &Code, t: usize) -> Code {
        let mut x = base.clone();
        for r in 0..t {
            x[r * self.n + self.n - 1] = 0;
        }
        x
    }

    /// The correct index: the move that takes x_t.g to x_(t+1).g; "stay" in the last round.
    fn correct_move(&self, base: &Code, t: usize, g: &Mask) -> usize {
        if t == self.k {
            return 0;
        }
        let (q, n) = (self.q, self.n);
        let c = base[t * n + n - 1] as usize;
        if self.fault {
            return 1 + (t * n + n - 1) * q + c;
        }
        let back = |p: usize| g.pi.iter().position(|&v| v == p).unwrap();
        let (i, j) = (back(t), back(n - 1));
        1 + (i * n + j) * q + c * g.gamma[j] % q * self.inv[g.gamma[i]] % q
    }

    fn zero_column(&self, x: &Code) -> bool {
        (0..self.n).any(|j| (0..self.k).all(|r| x[r * self.n + j] == 0))
    }
}

struct Run {
    a: usize,
    s: usize,
    level: usize,
    bad: bool,
    faults: usize,
}

/// One run. Runs are independent, so they are made one after another.
fn run(p: &Params, rng: &mut Rng) -> Run {
    let (n, l) = (p.n, p.k);
    let a = rng.below(2); // Alice's bit
    let base: Code = (0..l * n)
        .map(|e| {
            if e % n < l {
                (e / n == e % n) as u8
            } else {
                rng.below(p.q) as u8
            }
        })
        .collect();
    // Bob's strategy: Read or Dummy if j = 0, Relay_j if b1 = 1, and Stop_depth otherwise
    let (j, b1, b2, b3) = (rng.below(l + 1), rng.below(2), rng.below(2), rng.below(2));
    let depth = if j == 0 {
        l
    } else if b1 == 0 && b2 == 0 {
        j
    } else {
        j - 1
    };
    let relay = j != 0 && b1 == 1;
    let g: Vec<Mask> = (0..=l).map(|_| p.mask(rng)).collect();
    let (mut answers, mut h, mut faults): (Vec<Code>, Vec<Mask>, usize) = (vec![], vec![], 0);
    for t in 0..=l {
        // Bob to Alice: the request
        let y = if relay && t == j {
            let u = p.correct_move(&base, t - 1, &g[t - 1]);
            let y = p.act(&answers[u], &g[t]);
            // audit with both parties' secrets: the relayed request is the code that the proof predicts
            let want = if a == 1 {
                p.act(
                    &p.stair(&base, t),
                    &p.compose(&p.compose(&g[t - 1], &h[u]), &g[t]),
                )
            } else {
                p.act(&base, &p.compose(&h[u], &g[t]))
            };
            faults += (y != want) as usize;
            y
        } else {
            p.act(&p.stair(&base, if t <= depth { t } else { 0 }), &g[t])
        };
        // Alice to Bob: one masked code for each move
        h = (0..p.moves).map(|_| p.mask(rng)).collect();
        answers = (0..p.moves)
            .map(|u| {
                if a == 1 {
                    p.act(&p.apply_move(&y, u), &h[u])
                } else {
                    p.act(&base, &h[u])
                }
            })
            .collect();
    }
    let s = if j != 0 {
        (1 + b1) % 2
    } else if b1 == 0 && b2 == 0 {
        p.zero_column(&answers[0]) as usize
    } else {
        b3
    };
    Run {
        a,
        s,
        level: if relay && a == 1 { j } else { depth },
        bad: p.zero_column(&base),
        faults,
    }
}

fn main() {
    let mut arg = [7usize, 6, 1, 4, 1, 0];
    for (i, v) in std::env::args().skip(1).take(6).enumerate() {
        arg[i] = v.parse().expect("integer arguments");
    }
    let [q, n, lam, sessions, seed, fault] = arg;
    assert!(q >= 5 && q < 256 && (2..q).all(|d| q % d != 0) && n >= 2);
    let k = n / 2;
    let inv = (0..q)
        .map(|x| (1..q).find(|y| x * y % q == 1).unwrap_or(0))
        .collect();
    let p = Params {
        q,
        n,
        k,
        runs: 256 * (k + 1) * (k + 1) * lam,
        moves: q * n * n + 1,
        inv,
        fault: fault == 1,
    };
    println!(
        "q={q} n={n} L={k} moves={} runs={} messages={} codes/session={}",
        p.moves,
        p.runs,
        2 * k + 3,
        p.runs * (k + 1) * (p.moves + 1)
    );
    let (mut agree, mut all) = (0, Vec::new());
    let session = |i: usize| {
        let mut rng = Rng::new(seed as u64, i as u64);
        let key = rng.below(2); // Bob's key bit; he sends key + s for every run
        let runs: Vec<Run> = (0..p.runs).map(|_| run(&p, &mut rng)).collect();
        let ones = runs.iter().filter(|r| (key + r.s + r.a) % 2 == 1).count();
        ((2 * ones > p.runs) as usize == key, runs) // Alice's majority; a tie gives 0
    };
    std::thread::scope(|sc| {
        let jobs: Vec<_> = (0..4)
            .map(|w| sc.spawn(move || (w..sessions).step_by(4).map(session).collect::<Vec<_>>()))
            .collect();
        for job in jobs {
            for (ok, runs) in job.join().unwrap() {
                agree += ok as usize;
                all.extend(runs);
            }
        }
    });
    let (m, w) = (all.len() as f64, 8.0 * (k + 1) as f64);
    let fraction = |f: &dyn Fn(&Run) -> bool| all.iter().filter(|r| f(r)).count() as f64 / m;
    println!("keys agree in {agree}/{sessions} sessions; relay audit faults {}; base codes with a zero column {:.4}", all.iter().map(|r| r.faults).sum::<usize>(), fraction(&|r| r.bad));
    println!(
        "Pr[s=a] = {:.4} +- {:.4}; ideal {:.4}",
        fraction(&|r| r.s == r.a),
        0.5 / m.sqrt(),
        0.5 + 1.0 / w
    );
    println!("level a  8(L+1) E[sign * 1(level, a)]  std err  predicted");
    for level in 0..=k {
        for a in 0..2 {
            let (up, down) = (
                fraction(&|r| r.level == level && r.a == a && r.s == 1),
                fraction(&|r| r.level == level && r.a == a && r.s == 0),
            );
            let (mean, sq) = (w * (up - down), w * w * (up + down));
            println!(
                "{level:5} {a} {mean:+28.3} {:8.3} {:10}",
                ((sq - mean * mean) / m).sqrt(),
                if level == 0 { 2 * a as i32 - 1 } else { 0 }
            );
        }
    }
}
