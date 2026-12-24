#![forbid(unsafe_code)]
//! The session (SPEC section 6) over a pair of byte streams.
use crate::scheme::{code::range, coins::Stream, keccak::*, run::*};
use crate::{sys, Entropy, Params};
use std::io::{Read, Write};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// Why a session gave no key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The peer has other parameters.
    Hello,
    /// A record of the peer is not well formed.
    Malformed,
    /// A rejection sampler used up its tries.
    Sampler,
    /// A code has no encoding, or the elimination found no pivot.
    Window,
    /// The source of randomness failed.
    Entropy,
    /// The initiator's confirmation is wrong.
    Confirmation,
    /// The peer stopped and sent this code.
    Peer(u8),
    /// All batches failed.
    Batches,
    /// Reading or writing failed.
    Channel,
    /// The parameter file is not valid.
    Parameters,
}
impl Error {
    fn code(self) -> Option<u8> {
        use Error::*;
        [Hello, Malformed, Sampler, Window, Entropy, Confirmation].iter().position(|e| *e == self).map(|i| i as u8 + 1)
    }
}

/// The two roles of a session.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// I of the specification.
    Initiator,
    /// R of the specification.
    Responder,
}

/// The keys of a confirmed session. They are wiped on drop.
pub struct Keys([u8; 136]);
impl Keys {
    /// The AEAD key for what the given party sends.
    pub fn aead(&self, sender: Role) -> &[u8] {
        &self.0[64 + 32 * sender as usize..][..32]
    }
}
impl Drop for Keys {
    fn drop(&mut self) {
        sys::wipe(&mut self.0)
    }
}

/// Limits on time.
#[derive(Clone, Copy)]
pub struct Timing {
    /// A longer silence of the peer ends the session. A nanosecond is added for each multiply-add of the costliest record sent so far,
    /// and during the initiator's search a microsecond for each permutation.
    pub patience: Duration,
    /// Records leave at fixed times after the record before was sent or read: three times what their multiply-adds take at the
    /// speed measured at the start, and further quarters of that if the work took longer.
    pub paced: bool,
}

/// Public figures of a session.
#[derive(Clone, Debug, Default)]
pub struct Report {
    /// Runs played.
    pub runs: u32,
    /// Runs kept in the last batch.
    pub kept: u32,
    /// Calls of the key hash.
    pub calls: u64,
    /// Batches started.
    pub batches: u8,
    /// Communication rounds; in most of them both parties send.
    pub rounds: u64,
    /// Records that this party sent.
    pub records: u64,
    /// Records that missed their first send time.
    pub late: u64,
    /// Bytes sent by the initiator and by the responder.
    pub bytes: [u64; 2],
    /// The first bytes of the digests of these; test builds only.
    pub digests: [[u8; 16]; 2],
    /// Multiply-adds in matrix products.
    pub products: u64,
    /// Processor seconds and peak bytes of the process.
    pub usage: (f64, u64),
}

/// Records are sent and read in turn; reading stays this many behind.
const LAG: usize = 4;

/// Seconds for one multiply-add in a product of zeros: the best of some tries.
fn speed() -> f64 {
    let (mut a, mut b, mut c, rows) = (sys::Mat::default(), sys::Packed::default(), sys::Mat::default(), range(0, 512));
    a.shape(512, 512);
    c.shape(512, 512);
    b.set(sys::Rows(&a, &rows, 0), 512);
    let once = |_| {
        let start = Instant::now();
        b.product(29, false, sys::Rows(&a, &rows, 0), sys::Base::Zero, &mut c, &rows);
        start.elapsed()
    };
    (0..8).map(once).min().unwrap().as_secs_f64() / (1 << 27) as f64
}

/// Both parties send at the same time, so a thread takes in what arrives, up to a few records.
struct Link<W> {
    out: W,
    arrived: mpsc::Receiver<Vec<u8>>,
    held: Arc<(Mutex<usize>, Condvar)>,
    piece: (Vec<u8>, usize),
    record: Vec<u8>,
    /// Of what this party sent and of what it has read.
    digests: [Digest; 2],
    records: u64,
    timing: Timing,
    /// When the last record was sent or read.
    mark: Instant,
    late: u64,
    /// Seconds allowed for a multiply-add, the multiply-adds before the last record, and the most between two records.
    pace: f64,
    work: u64,
    most: u64,
}
impl<W: Write> Link<W> {
    fn new(mut input: impl Read + Send + 'static, out: W, room: usize, timing: Timing) -> Self {
        let ((tx, arrived), held) = (mpsc::channel(), Arc::new((Mutex::new(0), Condvar::new())));
        let count = held.clone();
        std::thread::spawn(move || {
            let mut b = vec![0; 1 << 16];
            loop {
                match input.read(&mut b) {
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Ok(n) if n > 0 => {
                        *count.1.wait_while(count.0.lock().unwrap(), |h| *h > room).unwrap() += n;
                        if tx.send(b[..n].to_vec()).is_err() {
                            return;
                        }
                    }
                    _ => return,
                }
            }
        });
        Link {
            out,
            arrived,
            held,
            piece: (vec![], 0),
            record: vec![],
            digests: [Digest::new(), Digest::new()],
            records: 0,
            timing,
            mark: Instant::now(),
            late: 0,
            pace: if timing.paced { 3. * speed() } else { 0. },
            work: 0,
            most: 0,
        }
    }
    /// Sends a record, status byte included; 'work' counts all multiply-adds so far.
    fn send(&mut self, record: &[u8], work: u64) -> Result<(), Error> {
        let done = work - self.work;
        (self.records, self.work, self.most) = (self.records + 1, work, self.most.max(done));
        if self.timing.paced {
            let quarter = self.pace * (done + (1 << 22)) as f64 / 4.;
            let used = (self.mark.elapsed().as_secs_f64() / quarter).ceil();
            self.late += (used > 4.) as u64;
            std::thread::sleep(Duration::from_secs_f64(quarter * used.max(4.)).saturating_sub(self.mark.elapsed()));
        }
        self.out.write_all(record).and_then(|_| self.out.flush()).map_err(|_| Error::Channel)?;
        self.digests[0].take(record);
        Ok(self.mark = Instant::now())
    }
    /// The content of the next record.
    fn receive(&mut self, n: usize) -> Result<&[u8], Error> {
        self.record.clear();
        while self.record.len() <= n {
            let (piece, at) = &mut self.piece;
            if *at == piece.len() {
                let patience = self.timing.patience.saturating_add(Duration::from_nanos(self.most));
                (*piece, *at) = (self.arrived.recv_timeout(patience).map_err(|_| Error::Channel)?, 0);
                *self.held.0.lock().unwrap() -= piece.len();
                self.held.1.notify_one();
            }
            let l = (piece.len() - *at).min(n + 1 - self.record.len());
            self.record.extend_from_slice(&piece[*at..*at + l]);
            *at += l;
            if self.record[0] != 0 {
                return Err(Error::Peer(self.record[0]));
            }
        }
        self.digests[1].take(&self.record);
        self.mark = Instant::now();
        Ok(&self.record[1..])
    }
}
impl<W> Drop for Link<W> {
    fn drop(&mut self) {
        *self.held.0.lock().unwrap() = 0;
        self.held.1.notify_one();
    }
}

struct Session<'a, W> {
    role: Role,
    party: Party<'a>,
    link: Link<W>,
    report: Report,
    /// The input of the key hash, and the bit positions in it of the kept runs.
    input: [u64; 17],
    kept: Vec<usize>,
}

/// Runs one session. The caller selects WipingAllocator, as some secrets are freed without wiping.
/// Keys are returned only to a party that has checked the other's tag or confirmation.
pub fn exchange(
    role: Role,
    par: &Params,
    entropy: &mut dyn Entropy,
    input: impl Read + Send + 'static,
    output: impl Write,
    timing: Timing,
) -> (Result<Keys, Error>, Report) {
    let lengths = (1..par.shape.len()).flat_map(|t| [par.commitment_bytes(t, 0), par.reply_bytes(t)]);
    let longest = lengths.chain([par.commitment_bytes(0, 0), par.pair_bytes()]).max().unwrap();
    let link = Link::new(input, output, (2 * LAG + 3) * (longest + 1) + 64 * par.block_bytes(BLOCK), timing);
    let mut s = Session { role, party: Party::new(par, vec![0; 64]), link, report: Report::default(), input: [0; 17], kept: vec![] };
    let keys = s.run(entropy);
    if let Some(code) = keys.as_ref().err().and_then(|e| e.code()) {
        let _ = s.link.send(&[code], s.link.work);
    }
    sys::wipe(&mut s.input);
    let digests = [0, 1].map(|i| &s.link.digests[i ^ role as usize]);
    let (bytes, digests) = (digests.map(|d| d.length), digests.map(|d| d.value()[..16].try_into().unwrap()));
    (
        keys,
        Report {
            bytes,
            digests,
            records: s.link.records,
            late: s.link.late,
            products: s.party.work.b.work,
            usage: sys::usage(),
            ..s.report
        },
    )
}

impl<W: Write> Session<'_, W> {
    /// The sender sends 'mine'; both get what was sent.
    fn say(&mut self, sender: Role, mine: &[u8]) -> Result<Vec<u8>, Error> {
        self.report.rounds += 1;
        if sender != self.role {
            return self.link.receive(mine.len()).map(|x| x.to_vec());
        }
        self.link.send(&[&[0], mine].concat(), self.link.work).map(|_| mine.to_vec())
    }
    /// Plays the runs of one batch.
    fn batch(&mut self) -> Result<(), Error> {
        let (par, first, party, link) = (self.party.par, self.report.runs, &mut self.party, &mut self.link);
        let (mut alice, mut bob, mut out) = (vec![], vec![], vec![0]);
        for r in first..first + par.runs as u32 {
            let is_bob = r % 2 != self.role as u32;
            (if is_bob { &mut bob } else { &mut alice }).push(party.setup(r, is_bob)?);
        }
        macro_rules! send {
            ($step:expr) => {{
                out.truncate(1);
                $step?;
                link.send(&out, party.work.b.work + party.moved)?
            }};
        }
        party.bits(self.report.batches, &mut alice)?;
        // A record that is read takes the place of one that was sent.
        for t in (0..par.shape.len()).rev() {
            party.round(&alice, t)?;
            for j in 0..alice.len() + LAG {
                if let Some(run) = alice.get_mut(j) {
                    send!(party.emit(run, t, j, &mut out));
                }
                if let Some(j) = j.checked_sub(LAG) {
                    party.take_commitment(t, j, link.receive(par.commitment_bytes(t, j))?)?;
                }
            }
            for j in 0..bob.len() + LAG {
                if let Some(run) = bob.get_mut(j) {
                    send!(if t > 0 { party.answer(run, t, j, &mut out) } else { party.pair(run, j, &mut out) });
                }
                match j.checked_sub(LAG) {
                    Some(j) if t > 0 => party.take_reply(&alice[j], t, j, link.receive(par.reply_bytes(t))?)?,
                    Some(j) => party.take_pair(j, link.receive(par.pair_bytes())?)?,
                    None => (),
                }
            }
        }
        // Blocks are written and read in turn; reading stays some blocks behind.
        let (blocks, lag, mut mine) = (par.samples.div_ceil(BLOCK), 32, vec![0]);
        let size = |i: usize| BLOCK.min(par.samples - i % blocks * BLOCK);
        for i in 0..bob.len() * blocks + lag {
            if let Some(run) = alice.get(i / blocks) {
                if i % blocks == 0 {
                    party.start_samples(run, i / blocks);
                }
                send!(party.samples(run, size(i), &mut out));
            }
            if let Some(i) = i.checked_sub(lag) {
                party.read_samples(&bob[i / blocks], size(i), link.receive(par.block_bytes(size(i)))?)?;
                if (i + 1) % blocks == 0 {
                    mine.push(party.verdict());
                }
            }
        }
        link.send(&mine, link.work)?;
        let theirs = link.receive(alice.len())?;
        if theirs.iter().any(|x| *x > 1) {
            return Err(Error::Malformed);
        }
        let mut runs: Vec<(&Run, u8)> = bob.iter().chain(&alice).zip(mine[1..].iter().chain(theirs).copied()).collect();
        runs.sort_by_key(|r| r.0.number);
        #[cfg(test)]
        runs.iter_mut().for_each(|r| r.1 = par.force.unwrap_or(r.1));
        for (at, (run, _)) in (320..).zip(runs).filter(|r| r.1 .1 == 0) {
            self.input[at / 64] |= (run.bit as u64) << (at % 64);
            self.kept.push(at);
        }
        self.report.runs += par.runs as u32;
        Ok(self.report.rounds += 2 * par.shape.len() as u64 + 2)
    }
    fn run(&mut self, entropy: &mut dyn Entropy) -> Result<Keys, Error> {
        use Role::{Initiator as I, Responder as R};
        let (par, me, mut e) = (self.party.par, self.role as usize, Keys([0; 136]));
        let e = e.0.first_chunk_mut().unwrap();
        entropy.draw(e)?;
        let nonce = xof::<32>(2, &[&[me as u8], e, &par.digest]);
        let mine = self.say(self.role, &[&b"eKX!"[..], &par.digest, &nonce].concat())?;
        let hello = [&mine, self.link.receive(68)?];
        if hello[0][..36] != hello[1][..36] {
            return Err(Error::Hello);
        }
        self.party.seed.copy_from_slice(&xof::<64>(3, &[&[me as u8], e, &hello[me][36..], &hello[1 - me][36..]]));
        self.party.open();
        let words = |x: &[u8]| -> Vec<u64> { x.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect() };
        let bytes = |mut x: [u64; 17]| {
            let y = Keys(core::array::from_fn(|i| (x[i / 8] >> (i % 8 * 8)) as u8));
            sys::wipe(&mut x);
            y
        };
        for attempt in 1..=par.batches {
            (self.report.batches, self.kept) = (attempt, vec![]);
            self.input.fill(0);
            (self.input[0], self.input[16]) = (8 | (attempt as u64) << 8 | 1 << 16, 0x9f << 56);
            self.batch()?;
            self.report.kept = self.kept.len() as u32;
            if !(par.floor..=par.cap).contains(&self.kept.len()) {
                continue;
            }
            let (hash, calls);
            if self.role == R {
                let salt = Stream::new(&self.party.seed, 8, 0, attempt as u32).take(32).to_vec();
                self.input[1..5].copy_from_slice(&words(&salt));
                (hash, calls) = (Some(key_hash(&self.input)), 1);
                self.say(R, &[&salt, &bytes(hash.unwrap()).0[..32]].concat())?;
            } else {
                let sent = self.say(R, &[0; 64])?;
                self.input[1..5].copy_from_slice(&words(&sent[..32]));
                (hash, calls) = search(&self.input, &self.kept, par.flips, &words(&sent[32..]));
            }
            self.report.calls += calls;
            let (keys, none) = (hash.map(bytes), vec![0; 33]);
            let mine = keys.as_ref().map_or(none.clone(), |k| [&[1], &k.0[32..64]].concat());
            // At most this many sets of flips.
            let sets = (1..=par.flips as u64).fold(1, |s, i| s * (self.kept.len() as u64 + i) / i);
            let patience = self.link.timing.patience;
            self.link.timing.patience = patience.saturating_add(Duration::from_micros(sets));
            let answer = self.say(I, &mine)?;
            self.link.timing.patience = patience;
            if answer != none {
                let differ = core::hint::black_box(answer.iter().zip(&mine).fold(0, |d, (a, b)| d | a ^ b));
                return keys.filter(|_| differ == 0).ok_or(Error::Confirmation);
            }
        }
        Err(Error::Batches)
    }
}
