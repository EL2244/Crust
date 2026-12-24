//! A whole exchange over an authenticated byte stream, with restarts (SPEC section 7).
use crate::kem::{decapsulate, encapsulate, generate, PublicKey};
use crate::{wipe::stack_after, Params};
use std::io::{Error, Read, Result, Write};

pub const ATTEMPTS: usize = 100;

pub struct Outcome {
    pub key: Vec<u8>,
    pub attempts: usize,
}

fn take<const N: usize>(source: &mut impl Read) -> Result<[u8; N]> {
    let mut out = [0; N];
    source.read_exact(&mut out).map(|_| out)
}

fn put(channel: &mut impl Write, message: &[u8]) -> Result<()> {
    channel.write_all(message).and_then(|_| channel.flush())
}

/// The recipient's side. The secret key is erased before the answer is sent.
pub fn receive(p: &Params, channel: &mut (impl Read + Write), coins: &mut impl Read) -> Result<Outcome> {
    let mut ciphertext = vec![0; p.ciphertext_bytes()];
    for attempts in 1..=ATTEMPTS {
        let (pk, sk) = stack_after(|| take(coins).map(|random| generate(p, &random)))?;
        put(channel, &pk)?;
        channel.read_exact(&mut ciphertext)?;
        let key = stack_after(|| decapsulate(sk, &ciphertext));
        put(channel, &[key.is_ok() as u8])?;
        if let Ok(key) = key {
            return Ok(Outcome { key, attempts });
        }
    }
    Err(Error::other("every attempt failed"))
}

/// The sender's side. Everything but the shared key is erased before the ciphertext is sent.
pub fn send(p: &Params, channel: &mut (impl Read + Write), coins: &mut impl Read) -> Result<Outcome> {
    let mut pk = vec![0; p.public_key_bytes()];
    for attempts in 1..=ATTEMPTS {
        channel.read_exact(&mut pk)?;
        let work = || take(coins).map(|random| encapsulate(&PublicKey::parse(p, &pk).unwrap(), &random));
        let (ciphertext, key) = stack_after(work)?;
        put(channel, &ciphertext)?;
        match take(channel)? {
            [0] => continue,
            [1] => return Ok(Outcome { key, attempts }),
            _ => return Err(Error::other("the recipient's answer is neither 0 nor 1")),
        }
    }
    Err(Error::other("every attempt failed"))
}
