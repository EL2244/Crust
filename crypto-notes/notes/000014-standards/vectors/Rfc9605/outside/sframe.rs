// Usage: cargo run --locked > ../sframe.vec
// Writes vectors on pseudorandom inputs (SplitMix64) by the crate sframe with the feature rust-crypto.
use sframe::{frame::*, header::SframeHeader, key::*, mls::*, ratchet::*, CipherSuite::*};
use sha2::{Digest, Sha256};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }
    fn bits(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next() >> (64 - n) } }
    fn word(&mut self) -> u64 { let n = self.next() % 65; self.bits(n) }
    fn bytes(&mut self, max: u64) -> Vec<u8> { (0..self.next() % max).map(|_| self.next() as u8).collect() }
}
fn x(b: &[u8]) -> String { "x".to_string() + &b.iter().map(|b| format!("{b:02x}")).collect::<String>() }

/// MLS-Exporter of RFC 9420 with SHA-256, by the crates hkdf and sha2, for strings of fewer than 64 bytes.
struct Exporter(u16);
fn expand(prk: &[u8], label: &str, context: &[u8], n: usize) -> Vec<u8> {
    let (label, mut out) = (format!("MLS 1.0 {label}"), vec![0; n]);
    let info = [&(n as u16).to_be_bytes(), &[label.len() as u8][..], label.as_bytes(), &[context.len() as u8], context].concat();
    hkdf::Hkdf::<Sha256>::from_prk(prk).unwrap().expand(&info, &mut out).unwrap();
    out
}
impl MlsExporter for Exporter {
    type BaseKey = Vec<u8>;
    type Error = std::convert::Infallible;
    fn export_secret(&self, label: &str, context: &[u8], n: usize) -> Result<Vec<u8>, Self::Error> {
        let secret = [self.0 as u8; 32];
        let key = expand(&expand(&secret, label, &[], 32), "exported", &Sha256::digest(context), n);
        println!("MLS.base_key 1 {} {} => {}", self.0, x(&secret), x(&key));
        Ok(key)
    }
}

fn main() {
    let mut r = Rng(9605);
    for suite in [AesCtr128HmacSha256_80, AesCtr128HmacSha256_64, AesCtr128HmacSha256_32, AesGcm128Sha256, AesGcm256Sha512] {
        let id = suite as u16;
        EncryptionKey::derive_from_mls(suite, &Exporter(id), MlsKeyId::from_key_id(0u64, MlsKeyIdBitRange::new(4, 6))).unwrap();
        for i in 0..6 {
            let (kid, base, start) = (r.word(), r.bytes(150), if i == 0 { u64::MAX - 1 } else { r.word() });
            let key = EncryptionKey::derive_from(suite, kid, &base).unwrap();
            let mut counter = MonotonicCounter::with_start_value(start, u64::MAX);
            let (mut turns, mut out) = (String::new(), String::new());
            for _ in 0..3 {
                let (metadata, pt) = (r.bytes(40), r.bytes(100));
                turns += &format!(" {kid} {} {}", x(&metadata), x(&pt));
                let Ok(frame) = MediaFrame::try_with_meta_data(&mut counter, &pt, &metadata) else { out += " fail"; continue };
                let mut ct = frame.encrypt(&key).unwrap().sframe_cipher_text().to_vec();
                out += &format!(" {}", x(&ct));
                for _ in 0..2 {
                    let pt = EncryptedFrame::try_with_meta_data(&ct, &metadata)
                        .and_then(|f| f.decrypt(&DecryptionKey::derive_from(suite, kid, &base)?));
                    println!("Client.decrypt {id} 1 {kid} {} fail {} {} => {}", x(&base), x(&metadata), x(&ct),
                        pt.map_or("fail".into(), |f| x(f.payload())));
                    let k = r.next() as usize % ct.len();
                    ct[k] ^= 1 << (r.next() % 8);
                }
            }
            println!("Client.encrypt {id} 1 {kid} {} {start}{turns} =>{out}", x(&base));
            let bits = 2 + r.next() % 62;
            let generation = r.bits(64 - bits);
            let id0 = RatchetingKeyId::new(generation, RatchetBits::new(bits as u8));
            let mut key = RatchetingEncryptionKey::derive_from(suite, id0, &base).unwrap();
            for step in 0..5 {
                println!("SenderKeys.KID {bits} {generation} {step} => {}", u64::from(key.key_id()));
                key = key.ratchet().unwrap();
            }
        }
    }
    for _ in 0..100 {
        let (e, s) = (r.next() % 32, r.next() % 32);
        let (context, index, epoch) = (r.bits(64 - e - s), r.bits(s), r.word());
        let kid = MlsKeyId::try_new(context, epoch, index, MlsKeyIdBitRange::new(e as u8, s as u8)).unwrap();
        println!("MLS.KID {s} {e} {context} {index} {epoch} => {}", u64::from(kid));
        // Any string as a header, with leading zeros in its values.
        let h: Vec<u8> = r.bytes(20).iter().enumerate().map(|(i, b)| if i > 0 && b % 2 == 0 { 0 } else { *b }).collect();
        println!("parse_ciphertext {} => {}", x(&h), SframeHeader::deserialize(&h).map_or("fail".into(), |p|
            format!("{} {} {} {}", p.key_id(), p.counter(), x(&h[..p.len()]), x(&h[p.len()..]))));
    }
}
