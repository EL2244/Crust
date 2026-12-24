mod attacks;
mod estimate;
mod rng;
mod solve;
mod worlds;

use estimate::{Estimated, Unknown};
use rng::Rng;
use solve::{Rule, Solved};
use worlds::{Ideal, Real, Weights, World, P, Q};

/// The mean of a sample and its standard error.
fn summary(sample: &[f64]) -> (f64, f64) {
    let count = sample.len() as f64;
    let mean = sample.iter().sum::<f64>() / count;
    let variance = sample.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (count - 1.0);
    (mean, (variance / count).sqrt())
}

/// The results of `run` on the seeds 0..runs.
fn in_parallel(runs: u64, run: impl Fn(u64) -> f64 + Sync) -> Vec<f64> {
    const THREADS: usize = 8;
    let share = |i: usize| (i as u64..runs).step_by(THREADS).map(&run).collect::<Vec<f64>>();
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..THREADS).map(|i| scope.spawn(move || share(i))).collect();
        threads.into_iter().flat_map(|thread| thread.join().unwrap()).collect()
    })
}

/// Runs the paper's simulator on random queries until its table has N/128 entries.
fn cost() {
    let size = 1 << 24;
    let mut world = Ideal::new(size, Estimated::default(), Rng::new(0));
    let mut rng = Rng::new(1);
    while world.table.pairs.len() < size / 128 {
        let y = rng.below(size);
        if rng.below(2) == 0 {
            world.forward(y);
        } else {
            world.inverse(rng.below(2), y);
        }
    }
    let answers = world.table.pairs.len() as f64;
    println!("n = 24, {answers} new answers, half forward and half inverse");
    println!("queries to F per answer  {:.2}", world.function_calls as f64 / answers);
    println!("calls of Est per answer  {:.2}", world.weights.calls as f64 / answers);
}

/// Compares the mean of Est with the solution of the balance equations, on a lopsided table.
fn estimates() {
    let size = 1 << 12;
    let mut table = worlds::Table::new(size);
    for x in 0..size / 128 {
        table.add(x, if x < 24 { [x, x] } else { [x + 64, x] });
    }
    let mut solved = Solved::new(size, Rule::Balanced(1e-12));
    solved.prepare(&table);
    let (mut estimated, mut rng) = (Estimated::default(), Rng::new(0));
    println!("{:<16}{:>8}   mean of Est", "unknown", "solved");
    let outputs = [(P, 24), (P, 64), (P, 999), (Q, 64), (Q, 88)].map(|(s, y)| Unknown::Output(s, y));
    for unknown in [0, 64, 999].map(Unknown::Sum).into_iter().chain(outputs) {
        let (name, exact) = match unknown {
            Unknown::Sum(z) => (format!("sum {z}"), (solved.h[z] - 1.0) / (2.5 * table.theta())),
            Unknown::Output(side, y) => (
                format!("output {y} of {}", ["P", "Q"][side]),
                (1.0 - solved.alpha[side][y]) / (5.0 * table.theta()),
            ),
        };
        let sample: Vec<f64> =
            (0..1_000_000).map(|_| estimated.est(&table, unknown, &mut rng)).collect();
        let (mean, error) = summary(&sample);
        println!("{name:<16}{exact:>8.4}   {mean:>7.4} +- {error:.4}");
    }
}

/// Runs both distinguishers in four worlds, with a subspace of N/8 strings.
fn distinguish(n: u64, runs: u64) {
    let size = 1 << n;
    println!("n = {n}, {runs} runs: mean statistic +- standard error");
    println!("{:<22}{:>18}{:>18}", "", "Kim", "Gunsing et al.");
    for (name, rule) in [
        ("real permutations", None),
        ("uniform simulator", Some(Rule::Uniform)),
        ("weights on sums only", Some(Rule::SumsOnly)),
        ("all weights", Some(Rule::Balanced(1e-4))),
    ] {
        print!("{name:<22}");
        for attack in [attacks::kim, attacks::gunsing] {
            let run = |seed| {
                let mut world: Box<dyn World> = match rule {
                    None => Box::new(Real::new(size, Rng::new(seed))),
                    Some(r) => Box::new(Ideal::new(size, Solved::new(size, r), Rng::new(seed))),
                };
                attack(&mut *world, size, size / 8)
            };
            let (mean, error) = summary(&in_parallel(runs, run));
            print!("{mean:>9.3} +- {error:.3}");
        }
        println!();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let number = |s: &str| s.parse().expect("not a number");
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["cost"] => cost(),
        ["estimates"] => estimates(),
        ["attacks", n, runs] => distinguish(number(n), number(runs)),
        _ => eprintln!("usage: cost | estimates | attacks <n> <runs>"),
    }
}
