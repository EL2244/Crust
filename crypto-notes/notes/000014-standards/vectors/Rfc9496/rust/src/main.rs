//! Usage, beside Cargo.toml: cargo run --locked > ../rust.vec
//! Prints rust.vec: both groups on pseudorandom inputs.
use curve25519_dalek::{ristretto::CompressedRistretto, RistrettoPoint, Scalar};
use ed448_goldilocks::{CompressedDecaf, DecafPoint, DecafScalar};

fn hex(b: &[u8]) -> String {
    format!("x{}", b.iter().map(|c| format!("{c:02x}")).collect::<String>())
}

/// The high bytes of Knuth's 64-bit linear congruential generator (MMIX).
fn bytes<const N: usize>(state: &mut u64) -> [u8; N] {
    std::array::from_fn(|_| {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*state >> 56) as u8
    })
}

fn main() {
    let r = &mut 9496;
    for _ in 0..40 {
        let e = |p: RistrettoPoint| hex(p.compress().as_bytes());
        let (a, b, mut s, mut c) = (bytes::<64>(r), bytes::<64>(r), bytes::<32>(r), bytes::<32>(r));
        (s[31], c[0], c[31]) = (s[31] & 15, c[0] & 254, c[31] & 127);
        let (p, q) = (RistrettoPoint::from_uniform_bytes(&a), RistrettoPoint::from_uniform_bytes(&b));
        let k = Scalar::from_canonical_bytes(s).unwrap();
        println!("ristretto255-derive {} => {}", hex(&a), e(p));
        println!("ristretto255-operations {} {} {} => {} {} {} {} b01", e(p), e(q), hex(&s), e(p + q), e(p - q), e(-p), e(k * p));
        println!("ristretto255-decode {} => {}", hex(&c), CompressedRistretto(c).decompress().map_or("fail".into(), e));

        let e = |p: DecafPoint| hex(p.compress().as_bytes());
        let (a, b, mut s, mut c) = (bytes::<112>(r), bytes::<112>(r), bytes::<56>(r), bytes::<56>(r));
        (s[55], c[0]) = (s[55] & 31, c[0] & 254);
        let (p, q) = (DecafPoint::from_uniform_bytes(&a), DecafPoint::from_uniform_bytes(&b));
        let k = DecafScalar::from_canonical_bytes(&s.into()).unwrap();
        println!("decaf448-derive {} => {}", hex(&a), e(p));
        println!("decaf448-operations {} {} {} => {} {} {} {} b01", e(p), e(q), hex(&s), e(p + q), e(p - q), e(-p), e(p * k));
        println!("decaf448-decode {} => {}", hex(&c), Option::from(CompressedDecaf(c).decompress()).map_or("fail".into(), e));
    }
}
