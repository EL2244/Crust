//! The algebraic attack of Section 6 of the paper, on small self-orthogonal codes over F_37.
//!
//!     attack given N K       solves ten instances of length N and dimension K from the right guess
//!     attack search N K      solves ten instances with nothing given, by trying every guess
//!     attack ranks N K       compares the dimensions modulo the squares with their prediction
//!     attack instance N K    prints a fresh instance

use std::collections::HashMap;
use std::io::Read;

const P: u32 = 37;

type Vector = Vec<u8>;
/// A code, as its reduced echelon basis.
type Code = Vec<Vector>;
/// A monomial, as the sorted list of its variables.
type Monomial = Vec<usize>;
/// Returns a random number below its argument.
type Coins<'a> = &'a mut dyn FnMut(usize) -> usize;

// Linear algebra

fn dot(a: &[u8], b: &[u8]) -> u8 {
    (a.iter().zip(b).map(|(&x, &y)| x as u32 * y as u32).sum::<u32>() % P) as u8
}

fn scale(v: &[u8], c: u32) -> Vector {
    v.iter().map(|&x| (x as u32 * c % P) as u8).collect()
}

/// Rows with their pivots. A row is 1 at its pivot, and 0 before it and at the pivots of earlier rows.
#[derive(Default)]
struct Echelon(Vec<(usize, Vector)>);

fn reduce(v: &[u8], rows: &[(usize, Vector)]) -> Vector {
    let mut sum: Vec<u32> = v.iter().map(|&x| x as u32).collect();
    for (pivot, row) in rows {
        let c = ((P - sum[*pivot] % P) % P) as u16;
        if c != 0 {
            for (s, &x) in sum[*pivot..].iter_mut().zip(&row[*pivot..]) {
                *s += (c * x as u16) as u32;
            }
        }
    }
    sum.iter().map(|s| (s % P) as u8).collect()
}

impl Echelon {
    fn insert(&mut self, v: &[u8]) {
        let v = reduce(v, &self.0);
        if let Some(pivot) = v.iter().position(|&x| x != 0) {
            let inverse = (1..P).find(|c| c * v[pivot] as u32 % P == 1).unwrap();
            self.0.push((pivot, scale(&v, inverse)));
        }
    }

    /// Changes x at the pivots so that it is orthogonal to every row.
    fn orthogonal(&self, mut x: Vector) -> Vector {
        for (pivot, row) in self.0.iter().rev() {
            x[*pivot] = (P as u8 - dot(&row[pivot + 1..], &x[pivot + 1..])) % P as u8;
        }
        x
    }

    fn code(&self) -> Code {
        let mut order: Vec<usize> = (0..self.0.len()).collect();
        order.sort_by_key(|&r| self.0[r].0);
        order.iter().map(|&r| reduce(&self.0[r].1, &self.0[r + 1..])).collect()
    }
}

// Instances

/// The code whose coordinate j is coordinate order[j] of the given one.
fn reorder(code: &Code, order: &[usize]) -> Code {
    let mut span = Echelon::default();
    for row in code {
        span.insert(&order.iter().map(|&i| row[i]).collect::<Vector>());
    }
    span.code()
}

/// A uniform self-orthogonal code, a permuted copy, and the order that turns the first into the second.
fn instance(n: usize, k: usize, coins: Coins) -> (Code, Code, Vec<usize>) {
    assert!(2 * k <= n, "a self-orthogonal code has rate at most 1/2");
    let mut span = Echelon::default();
    while span.0.len() < k {
        let x = span.orthogonal((0..n).map(|_| coins(P as usize) as u8).collect());
        if dot(&x, &x) == 0 {
            span.insert(&x);
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    for i in 1..n {
        order.swap(i, coins(i + 1));
    }
    let code = span.code();
    let copy = reorder(&code, &order);
    (code, copy, order)
}

// The ideal J

/// The coefficients of (1 - t^2)^(n-1) / (1 - t)^k up to the given degree. As long as they are positive,
/// they are the predicted dimensions of the polynomials on an [n, k] code modulo the squares of its coordinates.
fn series(n: usize, k: usize, degree: usize) -> Vec<i64> {
    let mut h = vec![0; degree + 1];
    h[0] = 1;
    for _ in 0..k {
        (1..=degree).for_each(|d| h[d] += h[d - 1]);
    }
    for _ in 1..n {
        (2..=degree).rev().for_each(|d| h[d] -= h[d - 2]);
    }
    h
}

fn first_zero_degree(n: usize, k: usize) -> usize {
    (1..).find(|&d| series(n, k, d)[d] <= 0).unwrap()
}

fn divides(u: &Monomial, v: &Monomial) -> bool {
    let mut rest = v.iter();
    u.iter().all(|a| rest.any(|b| a == b))
}

/// The monomials of one degree that lie outside a monomial ideal, in lexicographic order.
fn monomials(variables: usize, degree: usize, ideal: &[Monomial]) -> Vec<Monomial> {
    let mut list: Vec<Monomial> = vec![vec![]];
    for _ in 0..degree {
        list = list
            .iter()
            .flat_map(|u| (*u.last().unwrap_or(&0)..variables).map(move |a| [&u[..], &[a]].concat()))
            .filter(|v| !ideal.iter().any(|u| divides(u, v)))
            .collect();
    }
    list
}

/// Adds monomials in the m guessed coordinates to J, by degree and in lexicographic order, for as long as
/// the predicted dimension in the given degree stays positive. Returns J if the dimension ends at 1.
fn choose_ideal(n: usize, k: usize, m: usize, degree: usize) -> Option<Vec<Monomial>> {
    let shortened = series(n - m, k - m, degree);
    let dimension = |ideal: &[Monomial]| -> i64 {
        (0..=degree).map(|j| monomials(m, j, ideal).len() as i64 * shortened[degree - j]).sum()
    };
    // The squares of all coordinates sum to zero, so those of the guessed ones do so in the quotient.
    // The last square stands for this relation in the count. It is not a generator of J.
    let mut ideal = vec![vec![m - 1, m - 1]];
    for j in 1..=degree {
        for u in monomials(m, j, &ideal) {
            ideal.push(u);
            if dimension(&ideal) < 1 {
                ideal.pop();
                break;
            }
        }
    }
    (dimension(&ideal) == 1).then(|| ideal[1..].to_vec())
}

// The attack

/// One degree of the polynomials on a code, modulo J and the squares of all but the first m coordinates.
/// The variables are the k pivot coordinates, so their squares are monomials and need no equations.
struct Quotient {
    k: usize,
    m: usize,
    degree: usize,
    ideal: Vec<Monomial>,
    unknowns: HashMap<Monomial, usize>,
}

impl Quotient {
    fn new(k: usize, m: usize, degree: usize, mut ideal: Vec<Monomial>) -> Self {
        ideal.extend((m..k).map(|a| vec![a, a]));
        let unknowns = monomials(k, degree, &ideal).into_iter().zip(0..).collect();
        Quotient { k, m, degree, ideal, unknowns }
    }

    /// The quotient of predicted dimension 1 with the fewest guesses. It depends only on n and k.
    fn for_attack(n: usize, k: usize) -> Self {
        let degree = first_zero_degree(n, k) - 1;
        (3..k)
            .filter(|m| first_zero_degree(n - m, k - m) <= degree)
            .find_map(|m| Some(Quotient::new(k, m, degree, choose_ideal(n, k, m, degree)?)))
            .expect("no ideal gives dimension 1 at this size")
    }

    /// The unknown for the product of two monomials, unless the product is in the ideal.
    fn unknown(&self, u: &[usize], v: &[usize]) -> Option<usize> {
        let mut product = [u, v].concat();
        product.sort();
        self.unknowns.get(&product).copied()
    }

    /// The linear system: the square of each coordinate, times each monomial of the missing degree.
    fn equations(&self, code: &Code) -> Echelon {
        let mut system = Echelon::default();
        for u in monomials(self.k, self.degree - 2, &self.ideal) {
            let pairs = (0..self.k).flat_map(|a| (0..self.k).map(move |b| (a, b)));
            let terms: Vec<_> = pairs.filter_map(|(a, b)| Some((a, b, self.unknown(&u, &[a, b])?))).collect();
            for i in self.m..code[0].len() {
                let mut row = vec![0; self.unknowns.len()];
                for &(a, b, x) in &terms {
                    row[x] = ((row[x] as u32 + code[a][i] as u32 * code[b][i] as u32) % P) as u8;
                }
                system.insert(&row);
            }
        }
        system
    }

    /// Labels the coordinates by their entries in the codewords that the code and the guess determine.
    fn labelling(&self, code: &Code, guess: &[usize]) -> Option<Labelling> {
        let n = code[0].len();
        let others: Vec<usize> = (0..n).filter(|i| !guess.contains(i)).collect();
        let code = reorder(code, &[guess, &others].concat());
        let system = self.equations(&code);
        if (0..self.m).any(|a| code[a][a] == 0) || system.0.len() + 1 != self.unknowns.len() {
            return None; // the guessed coordinates are dependent, or the dimension is not 1
        }
        let functional = system.orthogonal(vec![1; self.unknowns.len()]);

        // One codeword for each monomial mu in the guessed coordinates, by its entries L(mu x_a) at the pivots.
        let words: Vec<Vector> = monomials(self.m, self.degree - 1, &self.ideal)
            .iter()
            .map(|mu| (0..self.k).map(|a| self.unknown(mu, &[a]).map_or(0, |x| functional[x])).collect())
            .collect();
        let label = |i: usize| -> Vector {
            let column: Vector = code.iter().map(|row| row[i]).collect();
            words.iter().map(|w| dot(w, &column)).collect()
        };
        let labels: Vec<Vector> = (self.m..n).map(label).collect();

        // The functional is known up to a scalar. Take the multiple whose sorted labels come first.
        let sorted = |c: u32| -> (Vec<Vector>, Vec<usize>) {
            let mut list: Vec<_> = labels.iter().map(|l| scale(l, c)).zip(others.iter().copied()).collect();
            list.sort();
            list.into_iter().unzip()
        };
        let (labels, coordinates) = (1..P).map(sorted).min()?;
        Some(Labelling { labels, coordinates: [guess, &coordinates].concat() })
    }
}

struct Labelling {
    /// The labels of the coordinates that were not guessed, in increasing order.
    labels: Vec<Vector>,
    /// The guessed coordinates, and then the others in the order of their labels.
    coordinates: Vec<usize>,
}

/// The order that turns the first code into the second, if they have the same labels.
fn matching(first: &Option<Labelling>, second: &Option<Labelling>) -> Option<Vec<usize>> {
    let (first, second) = (first.as_ref()?, second.as_ref()?);
    let mut order = vec![0; first.coordinates.len()];
    for (&i, &j) in first.coordinates.iter().zip(&second.coordinates) {
        order[j] = i;
    }
    (first.labels == second.labels).then_some(order)
}

// Experiments. The copy is labelled from its first m coordinates, and a guess says where these came from.

const TRIALS: usize = 10;

fn given(n: usize, k: usize, coins: Coins) {
    let q = Quotient::for_attack(n, k);
    let (mut solved, mut control) = (0, 0);
    for _ in 0..TRIALS {
        let (code, copy, secret) = instance(n, k, coins);
        let wanted = q.labelling(&copy, &Vec::from_iter(0..q.m));
        let answer = |guess: &[usize]| matching(&q.labelling(&code, guess), &wanted);
        solved += (answer(&secret[..q.m]).as_ref() == Some(&secret)) as usize;
        control += answer(&[&secret[..q.m - 1], &[secret[q.m]]].concat()).is_some() as usize;
    }
    println!("{}: solved {solved} of {TRIALS}; with one wrong coordinate {control} match", describe(n, &q));
}

fn search(n: usize, k: usize, coins: Coins) {
    let q = Quotient::for_attack(n, k);
    let mut guesses: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..q.m {
        guesses = guesses
            .iter()
            .flat_map(|g| (0..n).filter(|i| !g.contains(i)).map(|i| [&g[..], &[i]].concat()))
            .collect();
    }
    let (mut solved, mut ties) = (0, 0);
    for _ in 0..TRIALS {
        let (code, copy, secret) = instance(n, k, coins);
        let wanted = q.labelling(&copy, &Vec::from_iter(0..q.m));
        let answer = guesses.iter().find_map(|guess| matching(&q.labelling(&code, guess), &wanted));
        solved += (answer == Some(secret)) as usize;
        ties += wanted.is_some_and(|w| w.labels.windows(2).any(|pair| pair[0] == pair[1])) as usize;
    }
    println!("{}: solved {solved} of {TRIALS}; two coordinates share a label in {ties}", describe(n, &q));
}

fn describe(n: usize, q: &Quotient) -> String {
    format!("[{n}, {}] degree {}, {} guessed, {} unknowns", q.k, q.degree, q.m, q.unknowns.len())
}

fn ranks(n: usize, k: usize, coins: Coins) {
    let (code, ..) = instance(n, k, coins);
    print!("[{n}, {k}] found/predicted, from degree 2 on:");
    for degree in 2..=first_zero_degree(n, k) {
        let q = Quotient::new(k, 0, degree, vec![]);
        print!(" {}/{}", q.unknowns.len() - q.equations(&code).0.len(), series(n, k, degree)[degree].max(0));
    }
    println!();
}

fn print_instance(n: usize, k: usize) {
    let mut source = std::io::BufReader::new(std::fs::File::open("/dev/urandom").unwrap());
    let (code, copy, _) = instance(n, k, &mut |bound| {
        let mut bytes = [0; 8];
        source.read_exact(&mut bytes).unwrap();
        (u64::from_le_bytes(bytes) % bound as u64) as usize
    });
    for row in code.iter().chain(&copy) {
        println!("{}", row.iter().map(u8::to_string).collect::<Vec<_>>().join(" "));
    }
}

fn refuse(usage: &str) -> ! {
    eprintln!("{usage}");
    std::process::exit(2)
}

fn main() {
    let usage = "usage: attack given|search|ranks|instance N K";
    let args: Vec<String> = std::env::args().collect();
    let [_, command, n, k] = &args[..] else { refuse(usage) };
    let (n, k) = (n.parse().expect(usage), k.parse().expect(usage));

    let mut state = 1u64; // the experiments use a fixed generator, that of Knuth's MMIX, so that their output can be compared
    let coins = &mut |bound: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 32) as usize % bound
    };
    match command.as_str() {
        "given" => given(n, k, coins),
        "search" => search(n, k, coins),
        "ranks" => ranks(n, k, coins),
        "instance" => print_instance(n, k),
        _ => refuse(usage),
    }
}
