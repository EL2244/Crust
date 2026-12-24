//! Runs simulators for the Feistel construction against distinguishers.
mod attacks;
mod cipher;
mod earlier;
mod names;
mod script;
mod symbolic;
mod word;
use attacks::*;
use earlier::*;
use script::*;
use std::collections::BTreeMap;
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex,
};
use symbolic::*;
use word::*;

const RULES: [Rule; 4] = [Rule::First, Rule::Last, Rule::Random, Rule::Random];
/// Reads a name such as "sim-xor+fast": a simulator and its options, as listed in README.md.
fn target(name: &str, i: usize) -> Target {
    let rule = RULES[i % 4];
    let cut = name.find(|c| c == '-' || c == '+').unwrap_or(name.len());
    let opts: Vec<&str> = name[cut..].split(|c| c == '-' || c == '+').collect();
    let has = |o: &str| opts.contains(&o);
    let mut c = match &name[..cut] {
        "real" => return Target::Real,
        "six12" => return Target::Six12,
        "ten09" => return Target::Ten09(rule),
        "six08" => {
            return Target::Six08(Options08 {
                skip_completed: !has("skip"),
                virtual_chains: !has("virtual"),
                xor1: !has("xor1"),
                xor2: !has("xor2"),
                xor3: !has("xor3"),
                xor2_rounds: if has("swap") {
                    1
                } else if has("both") {
                    2
                } else {
                    0
                },
                ..Options08::full(rule)
            })
        }
        "sim" => Config::six(),
        "five1" => Config::five(1),
        "five2" => Config::five(2),
        _ => panic!("unknown target"),
    };
    c.rule = rule;
    c.xor &= !has("xor");
    c.meet &= !has("meet");
    c.first &= !has("first");
    c.second &= !has("second");
    c.repeated_only = has("distinct");
    for (k, n) in ["123", "234", "345", "456", "561", "612"].iter().enumerate() {
        c.kinds[k + 1] = !has(n)
    }
    c.literal = !has("fast");
    c.audit = has("audit");
    c.cross = has("cross");
    Target::Sym(c)
}
fn parallel<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (next, out) = (AtomicUsize::new(0), Mutex::new(vec![]));
    let threads = std::env::var("THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(6);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(sc, || loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let x = f(i);
                    out.lock().unwrap().push((i, x));
                })
                .unwrap();
        }
    });
    let mut v = out.into_inner().unwrap();
    v.sort_by_key(|x| x.0);
    v.into_iter().map(|x| x.1).collect()
}
/// One row of the table: n runs, where run i uses the script and order make(i).
fn row(label: &str, tname: &str, n: usize, pairs: usize, make: impl Fn(usize) -> (Script, Vec<usize>) + Sync) {
    print_row(label, tname, n, pairs, &make)
}
fn print_row(label: &str, tname: &str, n: usize, pairs: usize, make: &(dyn Fn(usize) -> (Script, Vec<usize>) + Sync)) {
    let res = parallel(n, |i| {
        let (s, o) = make(i);
        let fin = Finish { pairs, ..Finish::new(i as u64 / 4) };
        let (v, r) = compare(&s, &o, &target(tname, i), 1000 + i as u64, fin);
        (
            format!("{}{}", v, if r.early { " (before the final evaluation)" } else { "" }),
            r.queries,
            r.sizes.iter().sum::<usize>(),
            r.sim_queries,
            r.stats,
            r.test,
            s.test.is_some(),
        )
    });
    let mut count: BTreeMap<String, usize> = BTreeMap::new();
    let mut st = [0u64; 10];
    for x in &res {
        *count.entry(x.0.clone()).or_default() += 1;
        for j in 0..7 {
            st[j] += (x.4[j] > 0) as u64
        }
        st[7] = st[7].max(x.4[7]);
        st[8] += (x.4[8] > 0) as u64
    }
    let mx = |f: &dyn Fn(usize) -> u64| (0..n).map(f).max().unwrap();
    let test = if res[0].6 { format!("; sum is 0 in {}", res.iter().filter(|x| x.5).count()) } else { String::new() };
    println!(
        "| {} | {} | {} | {}{} | {} | {} | {} | {} |",
        label,
        tname,
        n,
        count.iter().map(|(k, v)| format!("{} {}", k, v)).collect::<Vec<_>>().join(", "),
        test,
        mx(&|i| res[i].1 as u64),
        mx(&|i| res[i].2 as u64),
        mx(&|i| res[i].3),
        format!("{}/{}/{}/{}", st[5], st[6], st[8], st[7])
    );
}
fn fixed(label: &str, ts: &[&str], n: usize, s: &Script) {
    for t in ts {
        row(label, t, n, usize::MAX, |_| (s.clone(), s.natural()))
    }
}
/// All orders of the queries if there are at most max, otherwise "sample" random orders.
fn orders(label: &str, ts: &[&str], max: usize, sample: usize, s: &Script) {
    for t in ts {
        match s.all_orders(max) {
            Some(o) => {
                let rep = if o.len() < 2000 { 16 } else { 1 };
                row(&format!("{}, all {} orders", label, o.len()), t, rep * o.len(), usize::MAX, |i| {
                    (s.clone(), o[i / rep].clone())
                })
            }
            None => row(&format!("{}, random orders", label), t, sample, usize::MAX, |i| {
                (s.clone(), s.random_order(&mut Rng::new(i as u64)))
            }),
        }
    }
}
fn named(n: &str) -> Script {
    let a: Vec<&str> = n.split(':').collect();
    let u = |i: usize| a[i].parse::<usize>().unwrap();
    match a[0] {
        "ex" => example(a[1]),
        "omitted" => omitted(a[1]),
        "mirror" => named(&n[7..]).mirror(),
        "five" => five(u(1), u(2), u(3) as u8),
        "three" => three_chains(u(1)),
        "ten" => ten(u(1), u(2), u(3)),
        "aux" => auxiliary(a[1]),
        "outer" => outer(),
        "family" => family(u(1), u(2), u(3) as u8, u(4), &mut Rng::new(u(5) as u64)),
        "growth" => growth(a[1], u(2)),
        "random" => random(u(1), u(2), u(3), &mut Rng::new(u(4) as u64)),
        _ => panic!("unknown script"),
    }
}
fn header() {
    println!("| attack | target | runs | outcome | queries | entries | cipher queries | runs with (Meet) / with (Xor) / with a completed wraparound chain of length 4 / most chains solved at once |\n|---|---|---|---|---|---|---|---|")
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let u = |i: usize| a[i].parse::<usize>().unwrap();
    let sim = ["sim"];
    match a[1].as_str() {
        "header" => header(),
        "trace" => {
            let s = named(&a[2]);
            names::start();
            let fin = Finish { mode: 0, seed: 0, pairs: usize::MAX, trace: a.len() > 5 };
            let (v, r) = compare(&s, &s.natural(), &target(&a[3], u(4)), 1, fin);
            println!(
                "outcome: {}; queries {}, entries by round {:?}, cipher queries of the simulator {}",
                v, r.queries, r.sizes, r.sim_queries
            )
        }
        "row" => fixed(&a[2], &[&a[3]], u(4), &named(&a[2])),
        "five" => {
            let k = u(2);
            fixed(
                "five-round attack, r = 5",
                &["real", "five1", "five2", "five1+audit", "five2+audit"],
                64,
                &five(5, 3, 0),
            );
            orders("five-round attack, r = 5", &["five1", "five2"], 0, 10 * k, &five(5, 3, 2));
            orders("the same in rounds 1-5, towards the plaintext", &sim, 400 * k, 20 * k, &five(6, 3, 0));
            orders("the same in rounds 2-6, towards the ciphertext", &sim, 400 * k, 20 * k, &five(6, 3, 0).mirror());
            for (c, p) in [(3, 1), (3, 2), (4, 0), (4, 1), (4, 2)] {
                orders(&format!("the same in rounds {}-{}, part {}", c - 2, c + 2, p), &sim, 0, 20 * k, &five(6, c, p))
            }
            orders("the same in rounds 1-5, part 2", &["sim+audit"], 0, 2 * k, &five(6, 3, 2));
            for r in 7..=10 {
                for c in [3, r - 2] {
                    orders(
                        &format!("the same, r = {}, rounds {}-{}", r, c - 2, c + 2),
                        &["sim+fast"],
                        0,
                        2 * k,
                        &five(r, c, 2),
                    )
                }
            }
        }
        "three" => {
            let k = u(2);
            let s = three_chains(6);
            fixed("one honest evaluation", &["six08-skip", "six08"], 64, &outer());
            orders("three chains", &["six08", "six08+swap", "six08+both"], 1000, 0, &s);
            orders("three chains, mirror image", &["six08"], 1000, 0, &s.mirror());
            orders("three chains", &sim, 1000, 0, &s);
            orders("three chains, mirror image", &sim, 1000, 0, &s.mirror());
            fixed("three chains", &["sim+audit"], 8, &s);
            for r in 7..=10 {
                orders(&format!("three chains, r = {}", r), &sim, 0, k, &three_chains(r))
            }
        }
        "family" => {
            // family target rounds chains runs pairs [shapes]
            for shape in 0..8u8 {
                for early in [0, 2] {
                    if a.len() > 7 && !a[7].contains(&shape.to_string()) {
                        continue;
                    }
                    if shape == 4 && a[2].starts_with("six") {
                        continue;
                    }
                    row(
                        &format!("family, r = {}, {} chains, shape {}, early {}", u(3), u(4), shape, early),
                        &a[2],
                        u(5),
                        u(6),
                        |i| {
                            let mut g = Rng::new(i as u64 * 64 + shape as u64 * 8 + early as u64);
                            let mut s = family(u(3), u(4), shape, early, &mut g);
                            if g.chance(1, 2) {
                                s = s.mirror()
                            }
                            let o = if g.chance(1, 4) { s.random_order(&mut g) } else { s.natural() };
                            (s, o)
                        },
                    )
                }
            }
        }
        "ten" => {
            let k = u(2);
            fixed("ten-round attack", &["ten09"], 64, &ten(10, 5, 9));
            fixed("ten-round attack", &sim, 16, &ten(10, 5, 9));
            fixed("ten-round attack, mirror image", &["ten09", "sim+fast"], 16, &ten(10, 5, 9).mirror());
            orders("ten-round attack", &["sim+fast"], 0, k, &ten(10, 5, 9));
            for r in 6..=9 {
                for t in ["sim+fast"] {
                    row(
                        &format!("ports to r = {}: all m, d, mirror images, random orders", r),
                        t,
                        if r == 6 { 10 * k } else { k },
                        usize::MAX,
                        |i| {
                            let mut g = Rng::new(i as u64);
                            let m = 2 + g.below(r - 1);
                            let d = 3 + g.below(r - 1);
                            let s = if g.chance(1, 2) { ten(r, m, d) } else { ten(r, m, d).mirror() };
                            let o = if g.chance(1, 2) { s.random_order(&mut g) } else { s.natural() };
                            (s, o)
                        },
                    )
                }
            }
            for (m, d) in [(5, 6), (5, 7), (5, 5), (3, 6), (3, 5)] {
                fixed(&format!("port to r = 6, m = {}, d = {}", m, d), &["six08", "sim"], 16, &ten(6, m, d))
            }
        }
        "auxiliary" => {
            let k = u(2);
            for w in ["virtual", "xor1", "xor2", "xor3"] {
                let s = auxiliary(w);
                fixed(&format!("configuration for {}", w), &[&format!("six08-{}", w), "six08", "six08+both"], 64, &s);
                orders(&format!("configuration for {}", w), &sim, 20 * k, 10 * k, &s);
                orders(&format!("configuration for {}, mirror image", w), &["sim+fast"], 20 * k, 10 * k, &s.mirror());
            }
            orders("encryption, F1, F2, F6, F5", &["six12", "sim"], 1000, 0, &outer())
        }
        "growth" => {
            // growth target script from to pairs
            for m in u(4)..=u(5) {
                let s = growth(&a[3], m);
                let (v, r) = compare(&s, &s.natural(), &target(&a[2], 2), 5, Finish { pairs: u(6), ..Finish::new(0) });
                let z = &r.sizes_early;
                println!(
                    "| {} | {} | {} | {} | {:?} | {} | {} | {} | {} | {} |",
                    a[3],
                    a[2],
                    m,
                    s.queries(),
                    z,
                    z.iter().sum::<usize>(),
                    r.stats[7],
                    r.sim_early,
                    z[6] * z[1] * z[1] * z[5] + z[1] * z[6] * z[6] * z[2],
                    v
                );
            }
        }
        "random" => {
            // random target rounds steps keys runs first
            row(
                &format!("random scripts, r = {}, at most {} queries, {} key(s)", u(3), u(4), u(5)),
                &a[2],
                u(6),
                40,
                |i| {
                    let mut g = Rng::new((u(7) + i) as u64);
                    let n = 4 + g.below(u(4) - 3);
                    let s = random(u(3), n, u(5), &mut g);
                    let o = s.natural();
                    (s, o)
                },
            )
        }
        "keys" => {
            // keys script target keys runs: copies of a script under several keys with the same seeds, or with the key changed in some queries
            let s = named(&a[2]);
            row(&format!("{}, {} keys", a[2], u(4)), &a[3], u(5), 20, |i| {
                let mut g = Rng::new(i as u64);
                let t = s.under_keys(u(4), i % 2 == 1, &mut g);
                let o = if i % 4 < 2 { t.natural() } else { t.random_order(&mut g) };
                (t, o)
            })
        }
        "many" => {
            for m in u(3)..=u(4) {
                // many target from to runs
                row(&format!("ex:many, m = {}", m), &a[2], u(5), usize::MAX, |i| {
                    let s = many(m, i / 4 % 3, &mut Rng::new(i as u64));
                    let o = s.natural();
                    (s, o)
                })
            }
        }
        "same" => {
            // the two ways of deciding checks give the same view
            let bad = parallel(u(3), |i| {
                let mut g = Rng::new(i as u64);
                let s = if i % 2 == 0 {
                    random(6 + i / 2 % 2, 12, 1 + i / 4 % 3, &mut g)
                } else {
                    family(6, 3, (i / 2 % 8) as u8, 2, &mut g)
                };
                let fin = Finish { pairs: 6, ..Finish::new(i as u64) };
                run(&s, &s.natural(), &target(&a[2], i), i as u64, fin).words
                    != run(&s, &s.natural(), &target(&format!("{}+fast", a[2]), i), i as u64, fin).words
            });
            println!(
                "{}: views differ between queried and indexed checks in {} of {} runs",
                a[2],
                bad.iter().filter(|&&b| b).count(),
                u(3)
            )
        }
        "short" => {
            // short script target runs n...
            let s = named(&a[2]);
            for n in &a[5..] {
                set_bits(n.parse().unwrap());
                let go = |i: usize| {
                    let r = run(&s, &s.natural(), &target(&a[3], i), i as u64, Finish::new(i as u64 / 4));
                    (
                        r.failure.or(if r.consistent { None } else { Some("inconsistent with the cipher") }),
                        r.sizes.iter().sum::<usize>(),
                    )
                };
                let (res, mut count, mut sizes) =
                    (parallel(u(4), go), BTreeMap::<_, usize>::new(), BTreeMap::<_, usize>::new());
                for x in &res {
                    *count.entry(x.0.unwrap_or("no failure")).or_default() += 1;
                    *sizes.entry(x.1).or_default() += 1
                }
                println!(
                    "| {} | n = {} | {} | {:?} | table size other than the most frequent one: {} |",
                    a[2],
                    n,
                    u(4),
                    count,
                    u(4) - sizes.values().max().unwrap()
                )
            }
        }
        _ => panic!("unknown command"),
    }
}
