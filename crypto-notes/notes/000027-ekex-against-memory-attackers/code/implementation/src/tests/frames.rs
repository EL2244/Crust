//! Bob's messages may depend on the two frame vectors b, b' of a reduced pair only through b + io b'. So a session is played again with
//! other frames that have the same sums and the same unpaired vectors, and all records must stay the same.
//! This file compiles the sources of the crate with its own type Stream.
#![allow(unused)]
#[path = "../entropy.rs"]
mod entropy;
#[path = "../session.rs"]
mod session;
#[path = "../sys/mod.rs"]
mod sys;
#[path = "mod.rs"]
mod tests;
#[path = "../scheme"]
mod scheme {
    pub mod chart;
    pub mod code;
    pub mod decode;
    pub mod dialogue;
    pub mod field;
    pub mod keccak;
    pub mod pack;
    pub mod params;
    #[path = "coins.rs"]
    pub mod real;
    pub mod run;
    pub mod coins {
        pub(crate) use crate::Stream;
    }
}
use scheme::{code::Work, field::Field, params::*, real};
use std::{collections::BTreeMap, io::Write, sync::Mutex};
use {entropy::*, session::*};

/// The frames to replace, by round and run: the field, the step, the header received, and whether the last sum is to change.
type Change = (Field, Step, Vec<Vec<u8>>, bool);
static CHANGES: Mutex<BTreeMap<(usize, u32), Change>> = Mutex::new(BTreeMap::new());

/// The stream of the crate, or given symbols in its place.
struct Stream(real::Stream, Option<std::vec::IntoIter<u8>>);
impl Stream {
    fn new(seed: &[u8], usage: u8, round: usize, run: u32) -> Stream {
        let mut coins = real::Stream::new(seed, usage, round, run);
        let change = if usage == 4 { CHANGES.lock().unwrap().remove(&(round, run)) } else { None };
        let given = change.map(|x| other_draw(&mut coins, x).into_iter());
        Stream(coins, given)
    }
    fn symbols(&mut self, f: Field, out: &mut [u8]) -> Result<(), Error> {
        let Some(given) = &mut self.1 else { return self.0.symbols(f, out) };
        Ok(out.fill_with(|| given.next().unwrap()))
    }
}
impl std::ops::Deref for Stream {
    type Target = real::Stream;
    fn deref(&self) -> &real::Stream {
        &self.0
    }
}
impl std::ops::DerefMut for Stream {
    fn deref_mut(&mut self) -> &mut real::Stream {
        &mut self.0
    }
}

/// Up to two draws that fail, and one that gives the other frame.
fn other_draw(coins: &mut real::Stream, (f, Step { y, y1, .. }, header, control): Change) -> Vec<u8> {
    let (free, failures, mut work) = (header[0].len(), header[0].last().unwrap() % 3, Work::default());
    // l uniform vectors orthogonal to the header: the free entries, then those at the pivots.
    let mut draw = |l: usize| -> Vec<Vec<u8>> {
        let mut x = vec![0; free * l];
        coins.symbols(f, &mut x).unwrap();
        let vectors = (0..l).map(|i| x[i..].iter().step_by(l).copied().collect::<Vec<_>>());
        vectors.map(|v| v.iter().copied().chain(header.iter().map(|u| f.neg(f.dot(u, &v)))).collect()).collect()
    };
    let r = free + WINDOW;
    work.frame(f, r, y, y, |v, _| Ok(draw(y + 16).iter().enumerate().for_each(|(i, x)| (0..r).for_each(|j| v.row_mut(j)[i] = x[j]))))
        .unwrap();
    let plus = |x: &[u8], c: u8, z: &[u8]| -> Vec<u8> { x.iter().zip(z).map(|(x, z)| f.add(*x, f.mul(c, *z))).collect() };
    let shown = |b: &[Vec<u8>]| -> Vec<(usize, Vec<u8>)> {
        (0..y1).map(|i| (i, b[i].clone())).chain((y1..y).step_by(2).map(|i| (i, plus(&b[i], f.io, &b[i + 1])))).collect()
    };
    let old: Vec<Vec<u8>> = (0..y).map(|i| work.a[3].row(i)[..r].to_vec()).collect();
    let (mut b, fixed) = (old.clone(), shown(&old));
    // For each sum l, the isometry x -> x + <x,l> w - (<x,w> + <x,l> <w,w>/2) l, with w orthogonal to all that is shown.
    for ((_, l), w) in fixed[y1..].iter().zip(draw(y)) {
        let w = fixed.iter().fold(w, |w, (i, z)| plus(&w, f.dot(&w, z), &b[*i]));
        for x in &mut b {
            let c = f.dot(x, l);
            *x = plus(&plus(x, c, &w), f.add(f.neg(f.dot(x, &w)), f.mul(f.mul(c, f.p / 2), f.dot(&w, &w))), l);
        }
    }
    assert!(shown(&b) == fixed && (y1..y).all(|i| b[i] != old[i]));
    f.scale(&mut b[y - 1], if control { f.p - 1 } else { 1 });
    b.extend(draw(16));
    vec![0; failures as usize * free * (y + 16)].into_iter().chain((0..free).flat_map(|j| b.iter().map(move |x| x[j]))).collect()
}

/// Keeps a copy of each record.
struct Tap<'a>(std::io::PipeWriter, &'a mut Vec<Vec<u8>>);
impl Write for Tap<'_> {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.1.push(b.to_vec());
        self.0.write_all(b).map(|_| b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
/// For each party: its records, a key or the error, and the number of multiply-adds.
fn play(par: &Params) -> [(Vec<Vec<u8>>, Result<Vec<u8>, Error>, u64); 2] {
    let ((r0, w0), (r1, w1)) = (std::io::pipe().unwrap(), std::io::pipe().unwrap());
    let party = |role, r, w| {
        let mut records = vec![];
        let (key, report) = exchange(role, par, &mut KnownAnswer(role, 0), r, Tap(w, &mut records));
        (records, key.map(|k| k.bytes().to_vec()), report.products)
    };
    std::thread::scope(|s| {
        let other = s.spawn(|| party(Role::Bob, r0, w1));
        [party(Role::Alice, r1, w0), other.join().unwrap()]
    })
}
fn main() {
    let par = Params::parse(include_str!("../../params/toy.txt")).unwrap();
    let (first, top) = (play(&par), par.shape.len() - 1);
    let rounds: Vec<usize> = (1..=top).filter(|t| par.step[*t].y > par.step[*t].y1).collect();
    // The control changes one sum in the last frame of run 0, which must show.
    for control in [false, true] {
        for (t, run) in rounds.iter().flat_map(|t| (0..par.runs).map(|run| (*t, run))) {
            let (s, record) = (par.chart(t), &first[0].0[1 + (top - t) * par.runs + run]);
            let mut note = vec![0; s.at(WINDOW)];
            s.read_header(&par, &record[1..], &mut note).unwrap();
            let header = (0..WINDOW).map(|a| s.head(&note, a).to_vec()).collect();
            CHANGES.lock().unwrap().insert((t, run as u32), (par.f, par.step[t], header, control && (t, run) == (rounds[0], 0)));
        }
        assert!((play(&par) != first) == control && CHANGES.lock().unwrap().is_empty(), "control: {control}");
    }
    println!("{} frames replaced, {} records unchanged", rounds.len() * par.runs, first[0].0.len() + first[1].0.len());
}
