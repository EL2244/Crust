//! Usage, beside Cargo.toml and after ../edwards: cargo run --locked >> ../../rust.vec
//! Prints the suites for secp256k1 and the NIST curves on pseudorandom inputs.
use elliptic_curve::sec1::ToSec1Point;
use hash2curve::GroupDigest;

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

macro_rules! suite {
    ($curve:ty, $name:literal, $msg:expr, $dst:expr) => {
        for (kind, p) in [("RO", <$curve>::hash_from_bytes(&[$msg], &[$dst])), ("NU", <$curve>::encode_from_bytes(&[$msg], &[$dst]))] {
            let p = p.unwrap().to_affine().to_sec1_point(false);
            println!("{}_SSWU_{kind}_ {} {} => {} {}", $name, hex($dst), hex($msg), number(p.x().unwrap()), number(p.y().unwrap()));
        }
    };
}

fn main() {
    let r = &mut 9380;
    for i in 0..8 {
        let (msg, dst) = (bytes(r, 7 * i), bytes(r, 5 * i + 1));
        suite!(k256::Secp256k1, "secp256k1_XMD:SHA-256", &msg, &dst);
        suite!(p256::NistP256, "P256_XMD:SHA-256", &msg, &dst);
        suite!(p384::NistP384, "P384_XMD:SHA-384", &msg, &dst);
        suite!(p521::NistP521, "P521_XMD:SHA-512", &msg, &dst);
    }
}
