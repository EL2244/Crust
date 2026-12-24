// Usage: cargo run --locked > ../libaegis.vec (needs a C compiler)
// Writes vectors on pseudorandom inputs by the crate aegis, which calls libaegis.
use aegis::*;

// A linear congruential generator with the constants of Knuth's MMIX.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); self.0 >> 33 }
    fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.next() as u8).collect() }
    fn length(&mut self, r: usize) -> usize { let k = self.next() as usize; [0, 1, r / 2, r - 1, r, r + 1, 2 * r, k % (3 * r)][k / 999 % 8] }
}
fn x(b: &[u8]) -> String { "x".to_string() + &b.iter().map(|b| format!("{b:02x}")).collect::<String>() }

macro_rules! variant { ($rng:ident, $aead:path, $mac:path, $k:expr, $d:expr, $id:expr, $t:expr) => {
    for _ in 0..5 {
        let r = 4096 / $k * usize::max($d, 1);
        let (k, n) = ($rng.bytes($k / 8), $rng.bytes($k / 8));
        let (m, a) = ($rng.length(r), $rng.length(r));
        let (m, a) = ($rng.bytes(m), $rng.bytes(a));
        let (key, nonce) = (&k[..].try_into().unwrap(), &n[..].try_into().unwrap());
        let (c, tag) = <$aead>::new(key, nonce).encrypt(&m, &a);
        let (v, id) = (format!("{} {}", $k, $d), $id + ($t / 16 - 1) * 100);
        println!("aegis-Encrypt {v} {} {} {} {} {} => {} {}", 8 * $t, x(&m), x(&a), x(&k), x(&n), x(&c), x(&tag));
        println!("aead-decrypt {id} {} {} {} {} => {}", x(&k), x(&n), x(&a), x(&[&c[..], &tag[..]].concat()), x(&m));
        let mut s = vec![0; m.len()];
        <$aead>::new(key, nonce).stream(&mut s);
        println!("aegis-Stream {v} {} {} {} => {}", 8 * m.len(), x(&k), x(&n), x(&s));
        let mut mac = <$mac>::new_with_nonce(key, nonce);
        mac.update(&m);
        println!("aegis-Mac {v} {} {} {} {} => {}", 8 * $t, x(&m), x(&k), x(&n), x(&mac.finalize()));
    }
}}
macro_rules! both { ($rng:ident, $m:ident, $aead:ident, $mac:ident, $k:expr, $d:expr, $id:expr) => {
    variant!($rng, $m::$aead<16>, $m::$mac<16>, $k, $d, $id, 16);
    variant!($rng, $m::$aead<32>, $m::$mac<32>, $k, $d, $id, 32);
}}

fn main() {
    let mut rng = Rng(10032);
    both!(rng, aegis128l, Aegis128L, Aegis128LMac, 128, 0, 32);
    both!(rng, aegis256, Aegis256, Aegis256Mac, 256, 0, 33);
    both!(rng, aegis128x2, Aegis128X2, Aegis128X2Mac, 128, 2, 34);
    both!(rng, aegis128x4, Aegis128X4, Aegis128X4Mac, 128, 4, 35);
    both!(rng, aegis256x2, Aegis256X2, Aegis256X2Mac, 256, 2, 36);
    both!(rng, aegis256x4, Aegis256X4, Aegis256X4Mac, 256, 4, 37);
}
