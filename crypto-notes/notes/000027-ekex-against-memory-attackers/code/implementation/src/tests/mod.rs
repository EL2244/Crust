//! Test vectors, and tests of the decoding and of the dialogues at the parameters of eKEX-402.
use crate::scheme::{coins::Stream, decode::Decoder, dialogue::*, field::*, params::*, run::*};
use crate::*;
use std::collections::BTreeMap;
mod kernels;

const EKEX_402: &str = "../checks/sets/eKEX-402.txt";

pub(crate) fn params(path: &str) -> Params {
    Params::parse(&std::fs::read_to_string(path).unwrap()).unwrap()
}
/// Plays the dialogues of one run, and shows each to 'look' with its form, from Alice's side and from Bob's. Returns Alice's side.
pub(crate) fn talk([p, q]: [&Party; 2], a: &mut Run, b: &mut Run, mut look: impl FnMut(usize, &Dialogues, &Dialogues)) -> Dialogues {
    let (par, mut x, mut y) = (p.par, Dialogues::new(p, a, true), Dialogues::new(q, b, false));
    for (form, slot) in par.slots() {
        assert!(x.live == y.live && x.speaks(par, form, slot) != y.speaks(par, form, slot));
        match (x.live, x.speaks(par, form, slot)) {
            (false, _) => break,
            (_, true) => y.hear(par, b, form, slot, x.say(par, a, form, slot).unwrap()).unwrap(),
            _ => x.hear(par, a, form, slot, y.say(par, b, form, slot).unwrap()).unwrap(),
        }
        if slot == par.top(form) + 5 {
            look(form, &x, &y)
        }
    }
    x
}
/// The errors of a dialogue, given the numbers x_t and y_t of its form.
pub(crate) fn errors(par: &Params, d: &Dialogues, values: &[Vec<u8>; 2]) -> Vec<u8> {
    let signed = |s: usize| values[s].iter().zip(s..).map(|(x, t)| par.f.neg_if(mask(d.said[0] & t as u8 & 1), *x)).collect::<Vec<_>>();
    let truth = par.strategy.values(par.f, d.start, &signed(0), &signed(1));
    truth.iter().zip(&d.said[1..]).map(|(t, m)| par.f.add(*m, par.f.neg(*t))).collect()
}
/// How often differences must be taken until Alice's errors after element 0 vanish.
pub(crate) fn height(f: Field, d: &Dialogues, errors: &[u8]) -> usize {
    let hers: Vec<u8> = errors[2 - d.start..].iter().step_by(2).copied().collect();
    let differences = |e: &Vec<u8>| Some(e.windows(2).map(|x| f.add(x[1], f.neg(x[0]))).collect());
    std::iter::successors(Some(hers), differences).take_while(|e| e.iter().any(|x| *x != 0)).count()
}

/// A line of KAT.txt has a parameter file, a seed, digests of what Alice and Bob sent, and the key.
fn known_answers(full_length: bool) {
    let lines = || include_str!("KAT.txt").lines().filter(|l| l.contains("two-runs") == full_length);
    assert_eq!(lines().count(), if full_length { 1 } else { 6 });
    for line in lines() {
        let words: Vec<&str> = line.split(' ').collect();
        let (par, (r0, w0), (r1, w1)) = (params(words[0]), std::io::pipe().unwrap(), std::io::pipe().unwrap());
        let party = |role, r, w| {
            let (key, report) = exchange(role, &par, &mut KnownAnswer(role, words[1].parse().unwrap()), r, w);
            let hex = |x: &[u8]| x.iter().map(|b| format!("{b:02x}")).collect::<String>();
            assert_eq!([&report.digests[0], &report.digests[1], key.unwrap().bytes()].map(hex), words[2..]);
        };
        std::thread::scope(|s| {
            s.spawn(|| party(Role::Bob, r0, w1));
            party(Role::Alice, r1, w0)
        });
    }
}
#[test]
fn vectors_on_short_codes() {
    known_answers(false)
}
#[test]
#[ignore]
fn vector_at_full_length() {
    known_answers(true)
}

/// Decoding alone, from numbers drawn with the distribution of the noise.
#[test]
#[ignore]
fn decoding() {
    let par = params(EKEX_402);
    let (f, mut p) = (par.f, Party::new(&par, vec![1; 64]));
    p.decoder = Decoder::new(&par);
    for j in 0..50 {
        let (mut run, mut mu, mut coins) = (p.setup(j).unwrap(), [0; 4], Stream::new(&p.seed, 7, 0, j));
        for _ in 0..par.samples {
            coins.symbols(f, &mut mu).unwrap();
            let mut heads = |n: usize| (u64::from_le_bytes(coins.take(8).try_into().unwrap()) >> (64 - n.min(64))).count_ones();
            let [a, b] = par.weight.map(|n| (0..n).step_by(64).map(|x| heads(n - x)).sum::<u32>());
            let noise = a + 2 * b + f.neg(f.reduce((par.weight[0] / 2 + par.weight[1]) as u32)) as u32;
            p.decoder.seen.push([mu[0], mu[1], mu[2], mu[3], f.add(f.reduce(noise), f.dot(&mu, &run.x[0][..4]))]);
        }
        p.decode(&mut run);
        assert_eq!(run.decoded, run.x[0][..4]);
    }
}

/// The dialogues alone, in 20,000 runs, before an eavesdropper who knows all the numbers x_t and y_t. For each of several clues
/// she learns her best guess of the bit on the even runs, and is scored on the odd ones.
#[test]
fn dialogues() {
    let par = &params(EKEX_402);
    let (f, m, [p, q]) = (par.f, par.shape.len(), [1, 2].map(|i| Party::new(par, vec![i; 64])));
    let (mut kept, mut seen) = ([0; 2], BTreeMap::<(&str, usize), BTreeMap<[usize; 2], [[i32; 2]; 2]>>::new());
    let runs = 20_000;
    for j in 0..runs {
        let (mut a, mut b, mut clues) = (p.setup(j).unwrap(), q.setup(j).unwrap(), vec![]);
        a.bit = a.parity[0];
        let (bit, at) = (a.bit as usize, |r: &Run, l: usize, i: usize| form_at(f, &r.x[l], i));
        let numbers = |i: usize| {
            let (offset, top) = (i / HALF, par.top(i));
            let (mut x, mut y) = (vec![0; top + 1], vec![0; top + 2]);
            for t in (0..=top).rev() {
                let own = (t + offset + bit) % 2 == 0;
                let hers = match (t, own) {
                    (0, true) => at(&a, m + 1, i % HALF),
                    (0, false) => f.add(at(&a, m, i), at(&a, 0, i) * (1 - offset as u8)),
                    _ => at(&a, t - offset, i),
                };
                x[t] = f.add(hers, y[t + 1] * !own as u8);
                y[t] = f.add(f.neg_if(mask((t + offset) as u8 & 1 ^ b.parity[i]), x[t]), at(&b, if t == 0 { m } else { t - offset }, i));
            }
            y.pop();
            [x, y]
        };
        let values: Vec<[Vec<u8>; 2]> = (0..MARKED).map(numbers).collect();
        let last: Vec<u8> = (0..HALF).map(|i| values[bit * HALF + i][1][0]).collect();
        a.decoded = (0..HALF).map(|i| f.mul(f.p / 2 + 1, form_at(f, &last, i))).collect();
        let end = talk([&p, &q], &mut a, &mut b, |form, d, bob| {
            let (e, top) = (errors(par, d, &values[form]), par.top(form));
            clues.push((("outcome and height", form), [(d.said[top + 3] + d.said[top + 4]) as usize, height(f, d, &e)]));
            clues.push((("g and first error", form), [d.said[0] as usize, e[1] as usize]));
            // The control is a secret of Bob's, which must give the bit away.
            clues.extend((form == MARKED - 1).then_some((("control", 0), [d.node, bob.secret])));
        });
        clues.push((("leaf", 0), [end.node, 0]));
        if end.live {
            kept[(a.bit != b.bit) as usize] += 1;
            clues.into_iter().for_each(|(kind, c)| seen.entry(kind).or_default().entry(c).or_default()[j as usize % 2][bit] += 1);
        }
    }
    println!("{runs} runs of the dialogues, {} agreeing and {} disagreeing", kept[0], kept[1]);
    assert!((14_500..15_000).contains(&kept[0]) && kept[1] < 30);
    for (kind, counts) in seen {
        let lead: i32 = counts.values().map(|[even, odd]| (even[0] - even[1]).signum() * (odd[0] - odd[1])).sum();
        let scored = counts.values().map(|[_, odd]| odd[0] + odd[1]).sum::<i32>() as f64;
        // Where she has no preference, her guess counts as half right.
        let (right, deviations) = (50. + 50. * lead as f64 / scored, lead as f64 / scored.sqrt());
        println!("{} {}: {right:.1}% of {scored} guesses right, {deviations:.1} standard deviations from chance", kind.0, kind.1);
        assert!(if kind.0 == "control" { deviations > 30. } else { deviations.abs() < 3.5 });
    }
}
