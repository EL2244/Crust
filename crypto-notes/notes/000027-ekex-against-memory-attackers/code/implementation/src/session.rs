#![forbid(unsafe_code)]
//! A session over a pair of byte streams.
use crate::scheme::{coins::Stream, dialogue::Dialogues, keccak::*, params::*, run::*};
use crate::{sys, Entropy};
use std::io::{Read, Write};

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
    /// Alice's confirmation is wrong.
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
    /// She chooses the bits.
    Alice,
    /// He learns them.
    Bob,
}

/// The key of a confirmed session. It is wiped on drop.
pub struct Key([u8; 136]);
impl Key {
    /// Its 512 bits.
    pub fn bytes(&self) -> &[u8] {
        &self.0[64..128]
    }
}
impl Drop for Key {
    fn drop(&mut self) {
        sys::wipe(&mut self.0)
    }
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
    /// Communication rounds.
    pub rounds: u64,
    /// Bytes sent by Alice and by Bob.
    pub bytes: [u64; 2],
    /// The first bytes of the digests of these; test builds only.
    pub digests: [[u8; 16]; 2],
    /// Multiply-adds in matrix products.
    pub products: u64,
    /// Processor seconds and peak bytes of the process.
    pub usage: (f64, u64),
}

/// A record is a status byte, which is 0 unless its sender has stopped, and a content whose length both parties know.
struct Link<R, W> {
    input: R,
    output: W,
    record: Vec<u8>,
    /// Of what this party sent and of what it has read.
    digests: [Digest; 2],
}
impl<R: Read, W: Write> Link<R, W> {
    /// Sends a record, status byte included.
    fn send(&mut self, record: &[u8]) -> Result<(), Error> {
        self.digests[0].take(record);
        self.output.write_all(record).and_then(|_| self.output.flush()).map_err(|_| Error::Channel)
    }
    /// Sends the record whose content 'write' appends.
    fn send_with(&mut self, write: impl FnOnce(&mut Vec<u8>) -> Result<(), Error>) -> Result<(), Error> {
        let mut record = vec![0];
        write(&mut record)?;
        self.send(&record)
    }
    /// The content of the next record.
    fn receive(&mut self, n: usize) -> Result<&[u8], Error> {
        self.record.resize(n + 1, 0);
        self.input.read_exact(&mut self.record[..1]).map_err(|_| Error::Channel)?;
        if self.record[0] != 0 {
            return Err(Error::Peer(self.record[0]));
        }
        self.input.read_exact(&mut self.record[1..]).map_err(|_| Error::Channel)?;
        self.digests[1].take(&self.record);
        Ok(&self.record[1..])
    }
}

struct Session<'a, R, W> {
    role: Role,
    party: Party<'a>,
    link: Link<R, W>,
    report: Report,
    /// The input of the key hash, and the bit positions in it of the kept runs.
    input: [u64; 17],
    kept: Vec<usize>,
}

/// Runs one session. The caller selects WipingAllocator, as some secrets are freed without wiping.
/// In the dialogues both parties write before they read, so each stream must buffer a kilobyte.
pub fn exchange(role: Role, par: &Params, entropy: &mut dyn Entropy, input: impl Read, output: impl Write) -> (Result<Key, Error>, Report) {
    let link = Link { input, output, record: vec![], digests: [Digest::new(), Digest::new()] };
    let mut s = Session { role, party: Party::new(par, vec![0; 64]), link, report: Report::default(), input: [0; 17], kept: vec![] };
    let key = s.run(entropy);
    if let Some(code) = key.as_ref().err().and_then(|e| e.code()) {
        let _ = s.link.send(&[code]);
    }
    sys::wipe(&mut s.input);
    let digests = [0, 1].map(|i| &s.link.digests[i ^ role as usize]);
    let (bytes, digests) = (digests.map(|d| d.length), digests.map(|d| d.value()[..16].try_into().unwrap()));
    (key, Report { bytes, digests, products: s.party.work.b.work, usage: sys::usage(), ..s.report })
}

impl<R: Read, W: Write> Session<'_, R, W> {
    /// The sender sends 'mine'; both get what was sent.
    fn say(&mut self, sender: Role, mine: &[u8]) -> Result<Vec<u8>, Error> {
        self.report.rounds += 1;
        if sender != self.role {
            return self.link.receive(mine.len()).map(|x| x.to_vec());
        }
        self.link.send(&[&[0], mine].concat()).map(|_| mine.to_vec())
    }
    /// Alice's side of the long messages.
    fn alice(&mut self, runs: &mut [Run]) -> Result<(), Error> {
        let (par, party, link) = (self.party.par, &mut self.party, &mut self.link);
        party.bits(self.report.batches, runs)?;
        for t in (0..par.shape.len()).rev() {
            party.round(runs, t)?;
            for (j, run) in runs.iter_mut().enumerate() {
                link.send_with(|out| party.emit(run, t, j, out))?;
            }
            for (j, run) in runs.iter().enumerate() {
                party.take_reply(run, t, j, link.receive(par.reply_bytes(t))?)?;
            }
        }
        for j in (0..runs.len()).step_by(2) {
            party.pairs(runs, j)?.iter().try_for_each(|record| link.send(record))?;
        }
        for run in runs {
            for _ in 0..par.samples / BLOCK {
                party.read_samples(run, link.receive(par.block_bytes(BLOCK))?)?;
            }
            party.decode(run);
        }
        Ok(())
    }
    /// Bob's side of the long messages.
    fn bob(&mut self, runs: &[Run]) -> Result<(), Error> {
        let (par, party, link) = (self.party.par, &mut self.party, &mut self.link);
        for t in (0..par.shape.len()).rev() {
            for j in 0..runs.len() {
                party.take_commitment(t, j, link.receive(par.commitment_bytes(t, j))?)?;
            }
            for j in (0..runs.len()).step_by(2) {
                party.answers(runs, t, j)?.iter().try_for_each(|record| link.send(record))?;
            }
        }
        for j in 0..runs.len() {
            party.take_pair(j, link.receive(par.pair_bytes())?)?;
        }
        for (j, run) in runs.iter().enumerate() {
            party.start_samples(run, j);
            (0..par.samples / BLOCK).try_for_each(|_| link.send_with(|out| party.samples(run, out)))?;
        }
        Ok(())
    }
    /// Plays the runs of one batch.
    fn batch(&mut self) -> Result<(), Error> {
        let (par, first, alice) = (self.party.par, self.report.runs, self.role == Role::Alice);
        let mut runs = (first..first + par.runs as u32).map(|r| self.party.setup(r)).collect::<Result<Vec<_>, _>>()?;
        if alice { self.alice(&mut runs) } else { self.bob(&runs) }?;
        let mut runs: Vec<(Dialogues, Run)> = runs.into_iter().map(|run| (Dialogues::new(&self.party, &run, alice), run)).collect();
        for (form, slot) in par.slots() {
            let (mut mine, mut theirs): (Vec<_>, Vec<_>) = runs.iter_mut().filter(|r| r.0.live).partition(|r| r.0.speaks(par, form, slot));
            self.link.send_with(|out| mine.iter_mut().try_for_each(|(d, run)| Ok(out.push(d.say(par, run, form, slot)?))))?;
            let heard = self.link.receive(theirs.len())?;
            theirs.iter_mut().zip(heard).try_for_each(|((d, run), x)| d.hear(par, run, form, slot, *x))?;
        }
        for (at, (_, run)) in (320..).zip(&runs).filter(|(_, (d, _))| d.live) {
            self.input[at / 64] |= (run.bit as u64) << (at % 64);
            self.kept.push(at);
        }
        self.report.runs += par.runs as u32;
        Ok(self.report.rounds += (2 * par.shape.len() + 2 + par.slots().count()) as u64)
    }
    fn run(&mut self, entropy: &mut dyn Entropy) -> Result<Key, Error> {
        let (par, me, mut e) = (self.party.par, self.role as usize, Key([0; 136]));
        let e = e.0.first_chunk_mut().unwrap();
        entropy.draw(e)?;
        let nonce = xof::<32>(2, &[&[me as u8], e, &par.digest]);
        let mine = self.say(self.role, &[&b"eKX\x81"[..], &par.digest, &nonce].concat())?;
        let hello = [&mine, self.link.receive(68)?];
        if hello[0][..36] != hello[1][..36] {
            return Err(Error::Hello);
        }
        self.party.seed.copy_from_slice(&xof::<64>(3, &[&[me as u8], e, &hello[me][36..], &hello[1 - me][36..]]));
        self.party.open();
        let words = |x: &[u8]| -> Vec<u64> { x.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect() };
        let bytes = |mut x: [u64; 17]| {
            let y = Key(core::array::from_fn(|i| (x[i / 8] >> (i % 8 * 8)) as u8));
            sys::wipe(&mut x);
            y
        };
        for attempt in 1..=BATCHES {
            (self.report.batches, self.kept) = (attempt, vec![]);
            self.input.fill(0);
            (self.input[0], self.input[16]) = (8 | (attempt as u64) << 8 | 1 << 16, 0x9f << 56);
            self.batch()?;
            self.report.kept = self.kept.len() as u32;
            if !(par.floor..=par.cap).contains(&self.kept.len()) {
                continue;
            }
            let (hash, calls);
            if self.role == Role::Bob {
                let salt = Stream::new(&self.party.seed, 8, 0, attempt as u32).take(32).to_vec();
                self.input[1..5].copy_from_slice(&words(&salt));
                (hash, calls) = (Some(key_hash(&self.input)), 1);
                self.say(Role::Bob, &[&salt, &bytes(hash.unwrap()).0[..32]].concat())?;
            } else {
                let sent = self.say(Role::Bob, &[0; 64])?;
                self.input[1..5].copy_from_slice(&words(&sent[..32]));
                (hash, calls) = search(&self.input, &self.kept, FLIPS, &words(&sent[32..]));
            }
            self.report.calls += calls;
            let (key, none) = (hash.map(bytes), vec![0; 33]);
            let mine = key.as_ref().map_or(none.clone(), |k| [&[1], &k.0[32..64]].concat());
            let answer = self.say(Role::Alice, &mine)?;
            if answer != none {
                let differ = core::hint::black_box(answer.iter().zip(&mine).fold(0, |d, (a, b)| d | a ^ b));
                return key.filter(|_| differ == 0).ok_or(Error::Confirmation);
            }
        }
        Err(Error::Batches)
    }
}
