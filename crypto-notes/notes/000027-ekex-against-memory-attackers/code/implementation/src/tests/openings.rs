//! Plays a batch in one process, and follows the opening of each run through every commitment, reply and coset.
//! From the openings it computes the true values of the dialogues, and checks that the errors fit the outcome.
use super::super::dialogue::*;
use super::*;
use crate::tests::{errors, height, params, talk};

/// Returns the numbers of correct decodings and of dialogues whose errors do not fit. A fault changes one secret before the dialogues.
fn play(par: &Params, fault: usize) -> (usize, usize) {
    let (f, k, h, runs, top) = (par.f, MARKED, HALF, par.runs, par.shape.len() - 1);
    // Alice, Bob, and an observer who reads all messages.
    let [mut p, mut q, mut eye] = [1, 2, 3].map(|i| Party::new(par, vec![i; 64]));
    [&mut p, &mut q, &mut eye].into_iter().for_each(Party::open);
    let [mut alice, mut bob] = [&p, &q].map(|x| (0..runs as u32).map(|j| x.setup(j).unwrap()).collect::<Vec<_>>());
    p.bits(1, &mut alice).unwrap();
    let masked = |x: &Party, usage, t, j: usize, z: &[u8]| {
        let ((to, signs), mut o) = (Stream::new(&x.seed, usage, t, j as u32).mask(z.len()).unwrap(), z.to_vec());
        (0..z.len()).for_each(|i| o[to[i] as usize] = f.neg_if(signs[i], z[i]));
        o
    };
    // The marked entries after Bob's negations and translation. Round M stands for the samples.
    let answered = |b: &Run, t: usize, x: &[u8]| {
        let mut y = x[..k].to_vec();
        y.chunks_mut(2).enumerate().for_each(|(i, c)| {
            let (s, d) = c.split_at_mut(1);
            b.negate(f, if t > top { 2 * i / h } else { t }, 2 * i, s, d)
        });
        (0..k).map(|i| if t == 0 && i < h { x[i] } else { f.add(y[i], b.x[t][i]) }).collect::<Vec<u8>>()
    };
    // Whether w.z is an opening of functional i in the last message of run j.
    let opens = |eye: &mut Party, s: Chart, j: usize, w: &mut Run, i: usize| {
        eye.unpack(j, s.body.next_multiple_of(2));
        fit(f, s, w, false, eye.group.notes.row(j), eye.group.body.row(0), &mut vec![])[..s.values]
            == *s.head(eye.group.notes.row(j), W + i)
    };
    let (mut sent, mut followed) = (vec![vec![]; runs], alice.clone());
    let mut entries = vec![[vec![vec![0; k]; top + 2], vec![vec![0; k]; top + 2]]; runs];
    for t in (0..=top).rev() {
        p.round(&alice, t).unwrap();
        (0..runs).for_each(|j| p.emit(&mut alice[j], t, j, &mut sent[j]).unwrap());
        (0..runs).for_each(|j| [&mut q, &mut eye].into_iter().for_each(|x| x.take_commitment(t, j, &sent[j]).unwrap()));
        for j in 0..runs {
            // A uniform first syndrome has no planted opening.
            let (w, planted, Step { s, u, c, .. }) = (&mut followed[j], alice[j].own(t) != 0 || t < top, par.step[t]);
            if alice[j].own(t) != 0 || t == top {
                w.z = alice[j].z.clone();
            }
            assert_eq!(opens(&mut eye, par.chart(t), j, w, 0), planted, "commitment {t} {j}");
            [entries[j][0][t], entries[j][1][t]] = [w.z[..k].to_vec(), answered(&bob[j], t, &w.z)];
            sent[j].clear();
            q.answer(&bob[j], t, j, &mut sent[j]).unwrap();
            p.take_reply(&alice[j], t, j, &sent[j]).unwrap();
            let shift = eye.shifts(w, t, &sent[j]).unwrap().0;
            eye.take_reply(w, t, j, &core::mem::take(&mut sent[j])).unwrap();
            let new: Vec<u8> = (0..u + c).map(|i| f.add((i < u) as u8, f.neg(shift[k + i]))).collect();
            let signs = masked(&q, 5, t, j, &w.z[k + s..]);
            w.z = [&entries[j][1][t][..], &new, &signs].concat();
            assert_eq!(opens(&mut eye, par.reply_chart(t), j, w, 0), planted, "reply {t} {j}");
            let marked = (0..k).map(|i| f.add(w.z[i], shift[i])).collect();
            w.z = [marked, masked(&p, 6, (t + top + 1) % (top + 2), j, &[vec![1; u], signs].concat())].concat();
        }
    }
    let (mut correct, mut misfits) = (0, 0);
    for (j, (a, b)) in alice.iter_mut().zip(&mut bob).enumerate() {
        let (w, bit) = (&mut followed[j], a.bit as usize);
        p.pair(a, j, &mut sent[j]).unwrap();
        [&mut q, &mut eye].into_iter().for_each(|x| x.take_pair(j, &sent[j]).unwrap());
        let (marked, zero) = (w.z[..k].to_vec(), vec![0; h]);
        w.z = [[&zero, &marked[..h]][bit], [&marked[h..], &zero][bit], &marked[bit * h..][..h], &w.z[k..]].concat();
        assert!(opens(&mut eye, par.last_chart(), j, w, 1 - bit) && opens(&mut eye, par.last_chart(), j, &mut a.clone(), bit));
        assert!(a.z[h - bit * h..][..h] == zero);
        let both: Vec<u8> = (0..k).map(|i| w.z[i] + a.z[i]).collect();
        [entries[j][1][top + 1], entries[j][0][top + 1]] = [answered(b, top + 1, &both), both];
        q.start_samples(b, j);
        for _ in 0..par.samples / BLOCK {
            let mut block = vec![];
            q.samples(b, &mut block).unwrap();
            p.read_samples(a, &block).unwrap();
        }
        p.decode(a);
        if a.decoded != entries[j][1][top + 1][bit * h..][..h] {
            continue;
        }
        correct += 1;
        match fault {
            1 => a.x[1][0] = f.add(a.x[1][0], 1),
            2 => b.parity[0] ^= 1,
            3 => b.x[0][k - 1] = f.add(b.x[0][k - 1], 1),
            _ => (),
        }
        talk([&p, &q], a, b, |form, d: &Dialogues, _| {
            let (last, round) = (par.top(form), |t: usize| if t == 0 { top + 1 } else { t - form / h });
            let e = errors(par, d, &[0, 1].map(|s| (0..=last).map(|t| form_at(f, &entries[j][s][round(t)], form)).collect()));
            let (closed, open1) = (d.said[last + 3] == 0, d.said[last + 4] == 1);
            // Element 0 needs an opening of the first commitment, so it is left out. Bob's errors are 0 or repeat Alice's.
            let his = (1..last + 2).filter(|i| (i + d.start) % 2 == 1).all(|i| if open1 { i == 1 || e[i] == e[i - 1] } else { e[i] == 0 });
            misfits += (!his || closed && height(f, d, &e) > 0) as usize;
        });
    }
    (correct, misfits)
}
#[test]
fn short_codes() {
    for par in ["params/toy.txt", "params/short-codes.txt"].map(params) {
        assert_eq!(play(&par, 0), (par.runs, 0));
    }
}
#[test]
fn faults_are_noticed() {
    let misfits = [1, 2, 3].map(|fault| play(&params("params/toy.txt"), fault).1);
    println!("{} injected faults, dialogues whose errors do not fit: {misfits:?}", misfits.len());
    assert!(misfits.iter().all(|x| *x > 0));
}
#[test]
#[ignore]
fn full_length() {
    assert_eq!(play(&params("params/two-runs.txt"), 0), (2, 0));
}
