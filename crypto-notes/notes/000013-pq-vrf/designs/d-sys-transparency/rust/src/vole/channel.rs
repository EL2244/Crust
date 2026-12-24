//! The padded messages of an inner protocol, and its challenges (proofs.md, "The wrapper").

use super::Ring;
use crate::field::Gf128;
use crate::hash::{self, Digest};

/// The prover's end, which sends each message under a one-time pad.
pub struct Sender {
    transcript: Digest,
    pads: Vec<Gf128>,
    pub(crate) sent: Vec<Gf128>,
}

impl Sender {
    pub fn new(transcript: Digest, pads: Vec<Gf128>) -> Self {
        Self {
            transcript,
            sent: Vec::with_capacity(pads.len()),
            pads,
        }
    }

    /// Hashes padded messages into the transcript, and returns the next challenge.
    fn absorb(&mut self, padded: &[u128]) -> Gf128 {
        let (challenge, transcript) = hash::inner(&self.transcript, padded);
        self.transcript = transcript;
        Gf128::new(challenge)
    }

    fn pad(&mut self, message: Gf128) -> u128 {
        let padded = message.add(self.pads[self.sent.len()]);
        self.sent.push(padded);
        padded.bits()
    }

    pub fn challenge(&mut self) -> Gf128 {
        self.absorb(&[])
    }

    /// Sends a message, and returns the challenge that follows it.
    pub fn send_one(&mut self, message: Gf128) -> Gf128 {
        let padded = self.pad(message);
        self.absorb(&[padded])
    }

    pub fn send_two(&mut self, first: Gf128, second: Gf128) -> Gf128 {
        let first = self.pad(first);
        let second = self.pad(second);
        self.absorb(&[first, second])
    }
}

/// The constraints' end. Adding its committed pad makes each message a committed value.
pub struct Receiver<R> {
    pub(super) transcript: Digest,
    sent: Vec<Gf128>,
    pads: Vec<R>,
    read: usize,
}

impl<R: Ring> Receiver<R> {
    pub(super) fn new(transcript: Digest, sent: Vec<Gf128>, pads: Vec<R>) -> Self {
        Self {
            transcript,
            sent,
            pads,
            read: 0,
        }
    }

    fn absorb(&mut self, padded: &[u128]) -> Gf128 {
        let (challenge, transcript) = hash::inner(&self.transcript, padded);
        self.transcript = transcript;
        Gf128::new(challenge)
    }

    /// The next message, as it was sent and without its pad.
    fn unpad(&mut self) -> (u128, R) {
        let padded = self.sent[self.read];
        let message = self.pads[self.read].plus(R::constant(padded));
        self.read += 1;
        (padded.bits(), message)
    }

    pub fn challenge(&mut self) -> Gf128 {
        self.absorb(&[])
    }

    /// Returns the next message, and the challenge that follows it.
    pub fn receive_one(&mut self) -> (R, Gf128) {
        let (padded, message) = self.unpad();
        (message, self.absorb(&[padded]))
    }

    pub fn receive_two(&mut self) -> (R, R, Gf128) {
        let (padded_first, first) = self.unpad();
        let (padded_second, second) = self.unpad();
        (first, second, self.absorb(&[padded_first, padded_second]))
    }
}
