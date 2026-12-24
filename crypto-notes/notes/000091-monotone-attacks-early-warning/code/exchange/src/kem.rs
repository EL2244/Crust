//! One attempt: key generation, encapsulation and decapsulation (SPEC sections 4 to 6).
use crate::{
    errors::ErrorVectors, mask_eq, matrix::Matrix, pack, reed_solomon::decode, unpack, Field, Label, Params, Q,
};

pub struct PublicKey {
    params: Params,
    matrix: Matrix,
    syndromes: Vec<u32>,
    digest: Vec<u8>,
}

impl PublicKey {
    /// Gives None if the length is wrong.
    pub fn parse(p: &Params, bytes: &[u8]) -> Option<Self> {
        (bytes.len() == p.public_key_bytes()).then(|| PublicKey {
            params: *p,
            matrix: Matrix::new(p, &bytes[..32]),
            syndromes: unpack(&bytes[32..]),
            digest: p.hash(Label::PublicKey, &[bytes]).bytes(64),
        })
    }

    fn tag_and_key(&self, body: &[u8], secret: &[u32]) -> (Vec<u8>, Vec<u8>) {
        let transcript = self.params.hash(Label::Transcript, &[&self.digest, body]).bytes(64);
        let mut out = self.params.hash(Label::TagAndKey, &[&transcript, &pack(secret)]);
        (out.bytes(64), out.bytes(32))
    }
}

pub struct SecretKey {
    public: PublicKey,
    errors: ErrorVectors,
}

/// The random bytes are the seed of the matrix (32) and the seed of the error vectors (64).
pub fn generate(p: &Params, random: &[u8; 96]) -> (Vec<u8>, SecretKey) {
    let seed = &random[..32];
    let errors = ErrorVectors::draw(p, &mut p.hash(Label::RecipientSecrets, &[random]));
    let bytes = [seed, &pack(&errors.recipient_syndromes(p, &Matrix::new(p, seed)))].concat();
    let public = PublicKey::parse(p, &bytes).unwrap();
    (bytes, SecretKey { public, errors })
}

/// Gives the ciphertext and the shared key.
pub fn encapsulate(pk: &PublicKey, random: &[u8; 64]) -> (Vec<u8>, Vec<u8>) {
    let (p, f) = (&pk.params, Field::new(pk.params.m));
    let coins = &mut p.hash(Label::SenderSecrets, &[&pk.digest, random]);
    let (secret, errors) = (p.polynomial(coins), ErrorVectors::draw(p, coins));
    let mut body = errors.sender_syndromes(p, &pk.matrix);
    body.extend((0..p.j * p.j).map(|x| {
        (errors.inner_product(x % p.j, &pk.syndromes[x / p.j * p.k..][..p.k]) + f.evaluate(&secret, x as u32)) % Q
    }));
    let body = pack(&body);
    let (tag, key) = pk.tag_and_key(&body, &secret);
    ([body, tag].concat(), key)
}

#[derive(Debug, PartialEq)]
pub enum Failure {
    WrongLength,
    /// Both parties must start again with fresh randomness.
    Restart,
}

/// Gives the shared key and a mask of all ones, or zeros in both. Panics if the length is wrong.
pub fn decapsulate_masked(sk: SecretKey, ciphertext: &[u8]) -> (Vec<u8>, u32) {
    let p = &sk.public.params;
    assert!(ciphertext.len() == p.ciphertext_bytes());
    let (body, tag) = ciphertext.split_at(ciphertext.len() - 64);
    let numbers = unpack(body);
    let (syndromes, y) = numbers.split_at(p.j * p.k);
    let entry = |x: usize| (y[x] + Q - sk.errors.inner_product(x / p.j, &syndromes[x % p.j * p.k..][..p.k])) % Q;
    let (secret, decoded) = decode(p, &(0..p.j * p.j).map(entry).collect::<Vec<_>>());
    let (again, key) = sk.public.tag_and_key(body, &secret);
    let accept = decoded & mask_eq(again.iter().zip(tag).fold(0, |d, (a, b)| d | a ^ b) as u32, 0);
    (key.iter().map(|b| b & accept as u8).collect(), accept)
}

/// Uses up the secret key. Branches only on the outcome, which is public.
pub fn decapsulate(sk: SecretKey, ciphertext: &[u8]) -> Result<Vec<u8>, Failure> {
    if ciphertext.len() != sk.public.params.ciphertext_bytes() {
        return Err(Failure::WrongLength);
    }
    let (key, accept) = decapsulate_masked(sk, ciphertext);
    (accept != 0).then_some(key).ok_or(Failure::Restart)
}
