//! Usage, beside Cargo.toml: cargo run --locked > ../../rust.vec, and then ../weierstrass
//! Prints the suites for Edwards curves and decaf448 on pseudorandom inputs.
use curve25519_dalek::EdwardsPoint;
use ed448_goldilocks::{Decaf448, Ed448};
use hash2curve::{ExpandMsgXof, GroupDigest};
use sha2::Sha512;

fn hex(b: &[u8]) -> String {
    format!("x{}", b.iter().map(|c| format!("{c:02x}")).collect::<String>())
}

/// A big-endian number in decimal.
fn number(b: &[u8]) -> String {
    num_bigint::BigUint::from_bytes_be(b).to_string()
}

/// The linear congruential generator of MMIX.
fn bytes(state: &mut u64, n: usize) -> Vec<u8> {
    (0..n).map(|_| {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*state >> 56) as u8
    }).collect()
}

fn main() {
    let r = &mut 9380;
    let little = |b: &[u8]| number(&b.iter().rev().copied().collect::<Vec<_>>());
    for i in 0..8 {
        let (msg, dst) = (bytes(r, 7 * i), bytes(r, 5 * i + 1));
        let line = |op: &str, out: String| println!("{op} {} {} => {out}", hex(&dst), hex(&msg));
        let (m, d): (&[&[u8]], &[&[u8]]) = (&[&msg], &[&dst]);
        for (kind, p) in [("RO", EdwardsPoint::hash_to_curve::<Sha512>(m, d)), ("NU", EdwardsPoint::encode_to_curve::<Sha512>(m, d))] {
            line(&format!("edwards25519-compressed-{kind}"), hex(p.compress().as_bytes()));
        }
        for (kind, p) in [("RO", Ed448::hash_from_bytes(&msg, &dst)), ("NU", Ed448::encode_from_bytes(&msg, &dst))] {
            let p = p.unwrap().to_affine();
            line(&format!("edwards448_XOF:SHAKE256_ELL2_{kind}_"), format!("{} {}", little(&p.x()), little(&p.y())));
        }
        let p = hash2curve::hash_from_bytes::<Decaf448, ExpandMsgXof<sha3::Shake256>>(m, d).unwrap();
        line("decaf448", hex(p.compress().as_bytes()));
    }
}
