//! The messages that contain codes: those of the rounds, and steps (a) and (b) of the final phase.
use super::{chart::*, code::*, coins::Stream, decode::Decoder, field::*, params::*, run::*};
use crate::sys::{self, transpose, Base, Mat, Rows};
use crate::Error;

const W: usize = WINDOW;
/// Symbols of each body that are interpolated at a time.
const STRIP: usize = 512;

/// One row for each run of a batch: the encoded body and the note of its last message.
#[derive(Default)]
pub(crate) struct Group {
    bodies: Mat,
    notes: Mat,
    /// Room for two decoded bodies and one note.
    body: Mat,
    note: Mat,
    /// The coefficients of the extra rows.
    coins: Mat,
}
/// The field of p^2 elements.
#[derive(Clone, Copy)]
struct Square(Field, u8);
impl Square {
    fn mul(self, x: [u8; 2], y: [u8; 2]) -> [u8; 2] {
        let ([a, b], [c, d]) = (x.map(u32::from), y.map(u32::from));
        [self.0.reduce(a * c + self.1 as u32 * b * d), self.0.reduce(a * d + b * c)]
    }
    fn sub(self, x: [u8; 2], y: [u8; 2]) -> [u8; 2] {
        [0, 1].map(|i| self.0.add(x[i], self.0.neg(y[i])))
    }
    fn inverse(self, x: [u8; 2]) -> [u8; 2] {
        let other = [x[0], self.0.neg(x[1])];
        self.mul(other, [self.0.inverse(self.mul(x, other)[0]), 0])
    }
}

impl Party<'_> {
    /// Once a session.
    pub(crate) fn open(&mut self) {
        self.room(self.par.runs);
        self.decoder = Decoder::new(self.par);
        self.helper.insert(Box::new(Party::new(self.par, self.seed.clone()))).room(1);
    }
    /// Does 'job' on row j, and at the same time on a copy of row j+1 if there is such a run.
    fn two<T: Send>(&mut self, j: usize, runs: &[Run], job: impl Fn(&mut Self, usize, &Run) -> T + Sync) -> (T, Option<T>) {
        let (Some(mut other), Some(next)) = (self.helper.take_if(|_| j + 1 < runs.len()), runs.get(j + 1)) else {
            return (job(self, j, &runs[j]), None);
        };
        other.group.bodies.row_mut(0).copy_from_slice(self.group.bodies.row(j + 1));
        other.group.notes.row_mut(0).copy_from_slice(self.group.notes.row(j + 1));
        let done = std::thread::scope(|s| {
            let second = s.spawn(|| job(&mut other, 0, next));
            (job(self, j, &runs[j]), Some(second.join().unwrap()))
        });
        self.work.b.work += core::mem::take(&mut other.work.b.work);
        self.helper = Some(other);
        done
    }
    /// Bob's replies with index j and j+1.
    pub(crate) fn answers(&mut self, runs: &[Run], t: usize, j: usize) -> Result<Vec<Vec<u8>>, Error> {
        let (a, b) = self.two(j, runs, |x, j, run| {
            let mut out = vec![0];
            x.answer(run, t, j, &mut out).map(|_| out)
        });
        [Some(a), b].into_iter().flatten().collect()
    }
    fn room(&mut self, v: usize) {
        let par = self.par;
        let all =
            || (0..par.shape.len()).map(|t| par.chart(t)).chain((1..par.shape.len()).map(|t| par.reply_chart(t))).chain([par.last_chart()]);
        let [body, note, n] =
            [|s: Chart| s.body + 64, |s: Chart| s.at(W + 1) + s.n + 64, |s: Chart| s.n].map(|x| all().map(x).max().unwrap());
        let (bodies, notes) = (Mat::exact(v, par.row_bytes(body)), Mat::exact(v, note));
        self.group = Group { bodies, notes, body: Mat::exact(2, body), note: Mat::exact(1, note), coins: Mat::exact(par.spare, n) };
    }
    /// Fresh coefficients of the extra rows for one elimination on d rows; the run's number is public.
    fn spare(&mut self, t: usize, run: &Run, d: usize) -> Result<(), Error> {
        let mut coins = Stream::new(&self.seed, 12, t, run.number);
        (0..self.par.spare).try_for_each(|i| coins.symbols(self.par.f, &mut self.group.coins.row_mut(i)[..d]))
    }
    pub(crate) fn bits(&self, attempt: u8, runs: &mut [Run]) -> Result<(), Error> {
        let mut coins = Stream::new(&self.seed, 9, 0, attempt as u32);
        for _ in 0..128 {
            runs.iter_mut().zip(coins.signs(self.par.runs)).for_each(|(r, x)| r.bit = x & 1);
            let ones = core::hint::black_box(runs.iter().map(|r| r.bit as usize).sum::<usize>() + self.par.pack[0]);
            if ones.wrapping_sub(runs.len() / 2) <= 2 * self.par.pack[0] {
                return Ok(());
            }
        }
        Err(Error::Sampler)
    }
    /// The body in row j, whose encoding has been checked.
    fn unpack(&mut self, j: usize, l: usize) {
        self.par
            .codec
            .decode(&self.group.bodies.row(j)[..self.par.row_bytes(l)], &mut self.group.body.row_mut(0)[..l.next_multiple_of(64)]);
    }
    fn keep<'b>(&mut self, j: usize, l: usize, bytes: &'b [u8]) -> Result<&'b [u8], Error> {
        self.group.bodies.row_mut(j)[..self.par.row_bytes(l)].copy_from_slice(&bytes[..self.par.row_bytes(l)]);
        get_row(self.par, bytes, self.group.body.row_mut(0), l)
    }
    /// The bodies of round t from row k on, from the first k; row i belongs to the point in the last two bytes of keys[i].
    fn interpolate(&mut self, t: usize, keys: &[u32]) {
        let (par, Work { b, a: [m, x, y, ..], .. }, bodies) = (self.par, &mut self.work, &mut self.group.bodies);
        let (f, k, l) = (par.f, par.pins(t), par.chart(t).body.next_multiple_of(2));
        let e = Square(f, (2..).find(|a| (1..f.p).all(|x| f.mul(x, x) != *a)).unwrap());
        let points: Vec<[u8; 2]> = keys.iter().map(|x| [*x as u8, (x >> 8) as u8]).collect();
        let all_but = |i: usize| (0..k).filter(|j| *j != i).fold([1, 0], |s, j| e.mul(s, e.sub(points[i], points[j])));
        let (weights, rest, all): (Vec<[u8; 2]>, _, _) = ((0..keys.len()).map(all_but).collect(), keys.len() - k, range(0, 2 * keys.len()));
        m.shape(rest, 2 * k);
        for i in 0..rest {
            for j in 0..k {
                let c = e.mul(weights[k + i], e.inverse(e.mul(weights[j], e.sub(points[k + i], points[j]))));
                [m.row_mut(i)[j], m.row_mut(i)[k + j]] = c;
            }
        }
        x.shape(2 * k, STRIP);
        y.shape(rest, STRIP);
        for from in (0..l).step_by(STRIP) {
            let (n, at) = (STRIP.min(l - from), from / 64 * par.group);
            // Row k+i is th times row i.
            for i in 0..k {
                let (row, turned) = x.pair(i, k + i);
                par.codec.decode(&bodies.row(i)[at..][..par.row_bytes(n)], &mut row[..n.next_multiple_of(64)]);
                for (o, x) in turned[..STRIP].as_chunks_mut().0.iter_mut().zip(row.as_chunks().0) {
                    let x = u16::from_le_bytes(*x);
                    *o = (x << 8 | (x >> 8) * e.1 as u16 & 255).to_le_bytes();
                }
            }
            b.set(Rows(x, &all[..2 * k], 0), n);
            b.product(f.p, false, Rows(m, &all[..rest], 0), Base::Zero, y, &all[..rest]);
            (0..rest).for_each(|i| par.codec.encode(&y.row(i)[..n], &mut bodies.row_mut(k + i)[at..][..par.row_bytes(n)]));
        }
    }
    fn point(&self, i: usize) -> u32 {
        (i / self.par.f.p as usize * 256 + i % self.par.f.p as usize) as u32
    }
    /// Relays the reply in row j, up to the chart of round t. The run with index j names the stream of the extra rows.
    fn relay(&mut self, t: usize, j: usize, run: &Run) -> Result<(), Error> {
        let (par, old, s, Step { u, c, .. }) = (self.par, self.par.reply_chart(t + 1), self.par.chart(t), self.par.step[t + 1]);
        self.unpack(j, old.body);
        self.spare(t, run, old.d)?;
        let (f, work, Group { notes, body, coins, .. }) = (par.f, &mut self.work, &mut self.group);
        let (note, all, k) = (notes.row_mut(j), range(0, old.n + 1), MARKED);
        old.load(0, note, body.row(0), &mut self.got.m);
        work.spread(f, old, 0, &self.got.m, 1, Some(note));
        shift(f, old, 0, note, &note[old.at(W + 1)..][..k + u + c], &mut work.a[5]);
        let at = [&all[..k + u], &all[k + u + c..old.n]].concat();
        let number = u32::from_le_bytes(*note[2 * W..].first_chunk().unwrap());
        work.shuffle(f, &at[k..], old.d + 1, Stream::new(&self.seed, 6, t, number).mask(s.n - k)?);
        let values = &all[old.n..old.n + !s.high as usize];
        let basis = work.chart(f, s, (coins, par.spare), [&at, values, &all[k + u..k + u + c]], k, note, body.row_mut(0))?;
        Ok(functional(f, s, s.high, &work.a[6], &basis, [0, 1], &mut note[s.at(W)..]))
    }
    /// The bodies of all runs in round t, and the notes of the relayed ones.
    pub(crate) fn round(&mut self, runs: &[Run], t: usize) -> Result<(), Error> {
        let (par, s, all, top) = (self.par, self.par.chart(t), range(0, runs.len()), t + 1 == self.par.shape.len());
        let (l, [least, most]) =
            (s.body.next_multiple_of(2), if top { [0; 2] } else { [runs.len() / 2 - par.pack[0], runs.len() / 2 + par.pack[0]] });
        let mut keys: Vec<u32> =
            runs.iter().enumerate().map(|(i, r)| ((r.own(t) | mask(top as u8)) as u32) << 16 | self.point(i)).collect();
        let mut swaps = vec![];
        if !top {
            let old = par.reply_chart(t + 1);
            sort(&mut keys, 0, runs.len(), 0, &mut swaps);
            sys::route(&mut self.group.bodies, &all, par.row_bytes(old.body), &swaps, &mut self.work.a[1]);
            sys::route(&mut self.group.notes, &all, old.at(W + 1) + old.n, &swaps, &mut self.work.a[1]);
        }
        let mut ahead = false;
        for j in 0..par.pins(t) {
            if core::mem::take(&mut ahead) {
                let other = &self.helper.as_ref().unwrap().group;
                self.group.body.row_mut(0).copy_from_slice(other.body.row(0));
                self.group.notes.row_mut(j).copy_from_slice(other.notes.row(0));
            } else if j < most {
                let (a, b) = self.two(j, &runs[..most], |x, j, run| x.relay(t, j, run));
                ahead = a.and(b.transpose())?.is_some();
            }
            let ((body, fresh), made) = (self.group.body.pair(0, 1), (keys[j] >> 16) as u8);
            Stream::new(&self.seed, 11, t, runs[j].number).symbols(par.f, &mut fresh[..if j < least { 1 } else { l }])?;
            body[s.body] = fresh[0];
            if j >= least {
                body[..l].iter_mut().zip(fresh).for_each(|(x, y)| *x = choose(made, *y, *x));
            }
            par.codec.encode(&body[..l], &mut self.group.bodies.row_mut(j)[..par.row_bytes(l)]);
        }
        self.interpolate(t, &keys);
        if !top {
            swaps.reverse();
            sys::route(&mut self.group.bodies, &all, par.row_bytes(l), &swaps, &mut self.work.a[1]);
            sys::route(&mut self.group.notes, &all, s.at(W + 1), &swaps, &mut self.work.a[1]);
        }
        sys::wipe(&mut swaps);
        Ok(sys::wipe(&mut keys))
    }
    /// The header and the commitment of a run that is not relayed, and the record of the run with index j.
    pub(crate) fn emit(&mut self, run: &mut Run, t: usize, j: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let (par, s, top, mut coins) =
            (self.par, self.par.chart(t), t + 1 == self.par.shape.len(), Stream::new(&self.seed, 10, t, run.number));
        let (f, Chart { r, free, .. }, l) = (par.f, s, s.body.next_multiple_of(2));
        self.unpack(j, l);
        self.opening(run, t, run.at(t));
        let (work, Group { bodies, notes, body, note: fresh, .. }) = (&mut self.work, &mut self.group);
        let (note, own) = (notes.row_mut(j), run.own(t));
        {
            work.frame(f, r, 2 * W, 0, |v, _| (0..r).try_for_each(|i| coins.symbols(f, &mut v.row_mut(i)[..2 * W + 16])))?;
            let [.., new, _, _, a] = &mut work.a;
            a.shape(3 * W, free + 2 * W);
            (0..W).for_each(|i| {
                a.row_mut(i)[..free + 2 * W].copy_from_slice(&[&[0; W], &new.row(i)[2 * W..r], &new.row(i)[..2 * W]].concat())
            });
            work.header(f, s, &range(0, W), [0, free, W], fresh.row_mut(0))?;
            let made = own | mask(top as u8);
            note[..s.at(W)].iter_mut().zip(fresh.row(0)).for_each(|(x, y)| *x = choose(made, *y, *x));
        }
        if top {
            Stream::new(&self.seed, 2, 0, run.number).symbols(f, &mut note[s.at(W)..][..s.d])?;
        }
        let mut value = fit(f, s, run, t == 0, note, body.row(0), &mut work.swaps);
        note[s.at(W)..][..s.values].iter_mut().zip(&value).for_each(|(x, y)| *x = choose(own, *y, *x));
        sys::wipe(&mut value);
        s.write_header(par, note, out);
        put_row(par, s.head(note, W), out);
        Ok(out.extend(&bodies.row(j)[..par.row_bytes(l) * (j < par.pins(t)) as usize]))
    }
    /// Bob reads the record with index j; after the last he finds the bodies that were not sent.
    pub(crate) fn take_commitment(&mut self, t: usize, j: usize, bytes: &[u8]) -> Result<(), Error> {
        let (s, note) = (self.par.chart(t), self.group.notes.row_mut(j));
        let bytes = s.read_header(self.par, bytes, note)?;
        let bytes = get_row(self.par, bytes, &mut note[s.at(W)..], s.values)?;
        if j < self.par.pins(t) {
            self.keep(j, s.body.next_multiple_of(2), bytes)?;
        }
        if j + 1 == self.par.runs {
            self.interpolate(t, &(0..=j).map(|i| self.point(i)).collect::<Vec<_>>());
        }
        Ok(())
    }
    /// The commitment with index j and the m new vectors from Frame(y), as rows of got.m and as columns of a[5], where row N+1+i is co_i.
    fn widen(&mut self, run: &Run, t: usize, j: usize, [y, y1, m]: [usize; 3]) -> Result<(), Error> {
        let (f, old @ Chart { n, r, free, .. }) = (self.par.f, self.par.chart(t % self.par.shape.len()));
        self.unpack(j, old.body.next_multiple_of(2));
        self.spare(t, run, old.d + m)?;
        let (work, rows, note, all) = (&mut self.work, &mut self.got.m, self.group.notes.row(j), range(0, r + m));
        old.load(m, note, self.group.body.row(0), rows);
        if y > 0 {
            let mut coins = Stream::new(&self.seed, 4, t, run.number);
            work.frame(f, r, y, y1, |v, b| {
                (0..free).try_for_each(|j| coins.symbols(f, &mut v.row_mut(j)[..y + 16]))?;
                b.set(Rows(v, &all[..free], 0), y + 16);
                Ok(b.product(f.p, true, Rows(rows, &all[..W], 0), Base::Zero, v, &all[free..r]))
            })?;
            work.b.set(Rows(rows, &all[..W], 0), free);
            work.b.product(f.p, true, Rows(&work.a[3], &all[..m], free), Base::Other(&work.a[3], &all[..m]), rows, &all[W..W + m]);
        }
        work.spread(f, old, m, rows, m + 1, Some(note));
        for i in 0..m {
            work.a[5].row_mut(n + 1 + i).fill(0);
            work.a[5].row_mut(n + 1 + i)[W + i] = 1;
        }
        Ok(())
    }
    /// Step (b): Alice's code and two cosets. Her streams have the round number M.
    fn pair(&mut self, run: &mut Run, j: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let (par, s, n, t, h) = (self.par, self.par.last_chart(), self.par.shape[0].0, self.par.shape.len(), HALF);
        self.widen(run, t, j, [h; 3])?;
        let (f, all, zero) = (par.f, range(0, n + h + 1), run.own(0));
        self.opening(run, t, (0..3 * h).map(|i| run.x[t + 1][i % h + i / (2 * h) * h] & [zero, !zero, 255][i / h]).collect());
        let (work, Group { notes, body, coins, .. }) = (&mut self.work, &mut self.group);
        let (note, at, [_, side, .., x, _]) = (notes.row_mut(j), [&all[..h], &all[n + 1..], &all[h..n]].concat(), &mut work.a);
        (0..2 * h).for_each(|i| x.row_mut(i)[s.d] = f.add(x.row(i)[s.d], run.x[t][i]));
        // (block 0, frame, block 1) if the bit is 1, else (frame, block 1, block 0).
        sys::route(x, &at[..3 * h], s.d + 1, &(0..2 * h as u32).map(|i| [i, i + h as u32, zero as i8 as u32]).collect::<Vec<_>>(), side);
        work.shuffle(f, &at[3 * h..], s.d + 1, Stream::new(&self.seed, 6, t, run.number).mask(n - 2 * h)?);
        let basis = work.chart(f, s, (coins, par.spare), [&at, &[], &[]], 3 * h, note, body.row_mut(0))?;
        let mut made = fit(f, s, run, true, note, body.row(0), &mut work.swaps);
        run.z_others.extend([run.bit ^ 1, run.bit]);
        s.write_header(par, note, out);
        put_row(par, &body.row(0)[..s.body], out);
        let relayed = work.a[6].row_mut(basis[s.d] as usize);
        relayed.iter_mut().zip(&mut made[..s.values]).for_each(|(x, y)| (*x, *y) = (choose(zero, *y, *x), choose(zero, *x, *y)));
        Ok([relayed, &mut made].iter().for_each(|x| put_row(par, &x[..s.values], out)))
    }
    /// The records of step (b) with index j and j+1.
    pub(crate) fn pairs(&mut self, runs: &mut [Run], j: usize) -> Result<Vec<Vec<u8>>, Error> {
        let (a, b) = self.two(j, runs, |x, j, run| {
            let (mut run, mut out) = (run.clone(), vec![0]);
            x.pair(&mut run, j, &mut out).map(|_| (run, out))
        });
        [Some(a), b].into_iter().flatten().zip(&mut runs[j..]).map(|(x, run)| x.map(|x| (*run = x.0, x.1).1)).collect()
    }
    /// Bob reads the code and the two cosets with index j.
    pub(crate) fn take_pair(&mut self, j: usize, bytes: &[u8]) -> Result<(), Error> {
        let s = self.par.last_chart();
        let bytes = s.read_header(self.par, bytes, self.group.notes.row_mut(j))?;
        let bytes = self.keep(j, s.body, bytes)?;
        (W..W + 2).try_fold(bytes, |x, i| get_row(self.par, x, &mut self.group.notes.row_mut(j)[s.at(i)..], s.values)).map(|_| ())
    }
    /// Bob's reply. In round 0 it is step (a) of the final phase.
    pub(crate) fn answer(&mut self, run: &Run, t: usize, j: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let (par, old, new, mut offset) = (self.par, self.par.chart(t), self.par.reply_chart(t), run.at(t));
        let (f, n, Step { s, u, c, y, y1, s1, m, last }) = (par.f, old.n, par.step[t]);
        self.widen(run, t, j, [y, y1, m])?;
        (W..W + m).for_each(|i| put_row(par, &self.got.m.row(i)[..old.free], out));
        let (work, Group { notes, body, coins, .. }) = (&mut self.work, &mut self.group);
        let (note, all) = (notes.row_mut(j), range(0, n + m + 1));
        let (x, k) = (&mut work.a[5], MARKED);
        // Step (a) leaves the first block of marked coordinates alone.
        let from = if t == 0 { HALF } else { 0 };
        offset[..from].fill(0);
        for i in (from..k).step_by(2) {
            let (a, b) = x.pair(i, i + 1);
            run.negate(f, t, i, a, b);
        }
        shift(f, old, m, note, &offset, x);
        for i in (k + s1..k + s).step_by(2) {
            let (a, b) = x.pair(i, i + 1);
            f.add_multiple(b, f.p - f.io, a);
        }
        let [tags, glued] = [0, 1].map(|i| all[k + s1..k + s].iter().skip(i).step_by(2).copied().collect::<Vec<_>>());
        work.shuffle(f, &all[k + s..n], old.d + m + 1, Stream::new(&self.seed, 5, t, run.number).mask(n - k - s)?);
        let at = [&all[..k], &all[n + 1..n + 1 + y1], &all[k..k + s1], &all[k + s..n]].concat();
        let values = [&all[n..n + !old.high as usize], &all[n + 1 + y1..], &tags].concat();
        let basis = work.chart(f, new, (coins, par.spare), [&at, &values, &glued], k + u + c, note, body.row_mut(0))?;
        new.write_header(par, note, out);
        put_row(par, &body.row(0)[..new.body], out);
        for i in 0..=last - c {
            functional(f, new, old.high, &work.a[6], &basis, [i, values.len()], &mut note[new.at(W)..]);
            put_row(par, new.head(note, W), out);
        }
        Ok(())
    }
    /// Alice reads the reply with index j, and translates the reduced pairs to 0.
    pub(crate) fn take_reply(&mut self, run: &Run, t: usize, j: usize, bytes: &[u8]) -> Result<(), Error> {
        let (par, s, Step { u, c, .. }) = (self.par, self.par.reply_chart(t), self.par.step[t]);
        let (mut shift, bytes) = self.shifts(run, t, bytes)?;
        let bytes = s.read_header(par, bytes, self.group.notes.row_mut(j))?;
        let bytes = self.keep(j, s.body, bytes)?;
        let (note, row) = (self.group.notes.row_mut(j), self.group.note.row_mut(0));
        let mut bytes = get_row(par, bytes, &mut note[s.at(W)..], s.values)?;
        for x in &shift[MARKED + u + c..] {
            bytes = get_row(par, bytes, row, s.values)?;
            par.f.add_multiple(&mut note[s.at(W)..], *x, &row[..s.values]);
        }
        note[s.at(W + 1)..][..MARKED + u + c].copy_from_slice(&shift[..MARKED + u + c]);
        note[2 * W..2 * W + 4].copy_from_slice(&run.number.to_le_bytes());
        Ok(sys::wipe(&mut shift))
    }
    /// The samples start from the last code with index j. In 'samples', rows R+2i and R+2i+1 hold P_i and Q_i.
    pub(crate) fn start_samples(&mut self, run: &Run, j: usize) {
        let s = self.par.last_chart();
        self.unpack(j, s.body.next_multiple_of(2));
        let (note, all) = (self.group.notes.row(j), range(0, s.n + 2));
        s.load(0, note, self.group.body.row(0), &mut self.got.m);
        self.work.spread(self.par.f, s, 0, &self.got.m, 0, None);
        let [p, q] = [0, 1].map(|i| all[s.r + i..s.n].iter().step_by(2).copied().collect::<Vec<_>>());
        let (pivots, free): (Vec<u32>, Vec<u32>) = all[..s.r].iter().partition(|i| note[..2 * W].get(**i as usize) == Some(&255));
        self.basis.shape(s.d + 2, s.values);
        transpose(
            &self.work.a[5],
            &[&all[W..s.r], &p].concat(),
            &mut self.basis,
            &[&all[s.g..s.d], &all[..s.g], &all[s.d..s.d + 1]].concat(),
        );
        self.basis.row_mut(s.d + 1)[..s.values].copy_from_slice(s.head(note, W + 1));
        (self.got.pivots, self.got.others) = ([free, p].concat(), [&q, &pivots, &all[s.n..]].concat());
        self.noise = Some(Stream::new(&self.seed, 7, 0, run.number));
    }
}
/// The symbols of the functional <.,z>. The run keeps what reads the answer: new rows, or samples if 'last'.
fn fit(f: Field, s: Chart, run: &mut Run, last: bool, note: &[u8], body: &[u8], swaps: &mut Vec<[u32; 3]>) -> Vec<u8> {
    let Chart { g, r, free, .. } = s;
    // u is z at the free coordinates less the sum of P_i(z) times the rows so far, as they are sent.
    let (mut z, mut value) = (run.z[..r].to_vec(), vec![0; s.n]);
    by_pivots(note, &mut z, swaps);
    let mut p: Vec<u8> = run.z[r..].chunks(2).map(|x| f.add(x[0], f.mul(f.io, x[1]))).collect();
    let mut u = [&z[W..], &value[..g]].concat();
    for (i, row) in s.rows(body).rev() {
        let before = f.add(f.dot(&row[..free], &u[..free]), f.neg(p[i]));
        f.add_multiple(&mut u, f.neg(p[i]), row);
        let x = f.mul(f.p / 2 + 1, f.add(before, f.dot(&row[..free], &u[..free])));
        value[i] = f.add(f.add(x, run.z[r + 2 * i]), f.add(f.dot(&row[free..], &p[..i]), u[free + i]));
    }
    u.truncate(free);
    if s.high {
        value.copy_within(..g, free);
        let (a, b) = value.split_at_mut(free);
        a.copy_from_slice(&u);
        (0..W).for_each(|i| f.add_multiple(a, f.neg(z[i]), s.head(note, i)));
        s.rows(body).for_each(|(i, row)| b[i] = f.add(b[i], f.neg(f.dot(&row[..free], a))));
    } else {
        (0..W).for_each(|i| value[g + i] = f.add(z[i], f.dot(s.head(note, i), &u)));
    }
    run.z_others.clear();
    (if last { [&p[..], &z[..W]] } else { [&u[..], &[]] }).iter().for_each(|x| run.z_others.extend(*x));
    [&mut z, &mut p, &mut u].into_iter().for_each(|x| sys::wipe(x));
    value
}
/// Shifts the first coordinates. In the low form row N of x becomes f.
fn shift(f: Field, s: Chart, m: usize, note: &[u8], by: &[u8], x: &mut Mat) {
    if s.high {
        return by.iter().enumerate().for_each(|(i, c)| x.row_mut(i)[s.d] = f.add(x.row(i)[s.d], *c));
    }
    let (row, (body, head)) = (x.row_mut(s.n), s.head(note, W).split_at(s.g));
    row.fill(0);
    row[..W].copy_from_slice(head);
    row[W + m..s.d + m].copy_from_slice(body);
    for (i, c) in by.iter().enumerate() {
        let (row, y) = x.pair(s.n, i);
        f.add_multiple(row, *c, y);
    }
}
/// Functional i of nf after 'chart'; 'high' is the form in which it went in.
fn functional(f: Field, s: Chart, high: bool, a: &Mat, basis: &[u32], [i, nf]: [usize; 2], out: &mut [u8]) {
    let row = |j: usize| a.row(basis[j] as usize);
    if high {
        out[..s.values].copy_from_slice(&row(s.d)[..s.values])
    } else if s.high {
        // A self-dual code: the free part H of the header is square, and its inverse is minus its transpose.
        let (x, q) = out.split_at_mut(W);
        x.fill(0);
        (s.g..s.d).for_each(|j| f.add_multiple(x, f.neg(row(j)[i]), &row(j)[nf..]));
        (0..s.g).for_each(|j| q[j] = f.add(row(j)[i], f.neg(f.dot(x, &row(j)[nf..nf + W]))))
    } else {
        (0..s.d).for_each(|j| out[j] = row(j)[i])
    }
}
#[cfg(test)]
#[path = "../tests/openings.rs"]
mod openings;
