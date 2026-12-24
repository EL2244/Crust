// Usage, beside Cargo.toml: cargo run --locked > ../widths.vec
// Writes KECCAK-p[b, nr] of pseudorandom states (xorshift64), for every width, by the round function of the keccak
// crate. The rounds with negative indices and the sponge around the permutation are written here.
use keccak::{keccak_p, LaneSize};
use std::ops::*;

#[derive(Copy, Clone, Debug, Default, PartialEq)]
struct Lane<const L: usize>(u64);
const fn mask(l: usize) -> u64 { u64::MAX >> (64 - (1 << l)) }
impl<const L: usize> BitAnd for Lane<L> { type Output = Self; fn bitand(self, o: Self) -> Self { Lane(self.0 & o.0) } }
impl<const L: usize> BitXor for Lane<L> { type Output = Self; fn bitxor(self, o: Self) -> Self { Lane(self.0 ^ o.0) } }
impl<const L: usize> BitAndAssign for Lane<L> { fn bitand_assign(&mut self, o: Self) { self.0 &= o.0 } }
impl<const L: usize> BitXorAssign for Lane<L> { fn bitxor_assign(&mut self, o: Self) { self.0 ^= o.0 } }
impl<const L: usize> Not for Lane<L> { type Output = Self; fn not(self) -> Self { Lane(!self.0 & mask(L)) } }
impl<const L: usize> LaneSize for Lane<L> {
    const KECCAK_F_ROUND_COUNT: usize = 12 + 2 * L;
    fn truncate_rc(rc: u64) -> Self { Lane(rc & mask(L)) }
    fn rotate_left(self, n: u32) -> Self {
        let (w, n) = (1u32 << L, n % (1 << L));
        Lane(if n == 0 { self.0 } else { (self.0 << n | self.0 >> (w - n)) & mask(L) })
    }
}

type State<const L: usize> = [Lane<L>; 25];
fn bit<const L: usize>(a: &State<L>, i: usize) -> bool { a[i >> L].0 >> (i % (1 << L)) & 1 == 1 }
fn hex(bits: &[bool]) -> String {
    bits.chunks(8).map(|c| format!("{:02x}", c.iter().rev().fold(0, |n, &b| 2 * n + b as u8))).collect()
}
fn state<const L: usize>(a: &State<L>) -> String { hex(&(0..25 << L).map(|i| bit(a, i)).collect::<Vec<_>>()) }
fn next(x: &mut u64) -> u64 { *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; *x }

// The constant term of x^t modulo x^8 + x^6 + x^5 + x^4 + 1, dividing by x if t is negative.
fn rc(t: i64) -> u64 {
    let mut p = 1u64;
    for _ in 0..t { p = p << 1 ^ if p & 0x80 != 0 { 0x171 } else { 0 } }
    for _ in t..0 { p = (p ^ if p & 1 != 0 { 0x171 } else { 0 }) >> 1 }
    p & 1
}
fn constant(l: usize, ir: i64) -> u64 { (0..=l).map(|j| rc(j as i64 + 7 * ir) << ((1 << j) - 1)).sum() }

// The crate's last round, with its constant exchanged for that of the index ir.
fn round<const L: usize>(a: &mut State<L>, ir: i64) {
    keccak_p(a, 1);
    a[0].0 ^= constant(L, 11 + 2 * L as i64) ^ constant(L, ir)
}

fn sponge<const L: usize>(r: usize, n: &[bool], d: usize) -> Vec<bool> {
    let mut p = [n, &[true]].concat();
    while (p.len() + 1) % r != 0 { p.push(false) }
    p.push(true);
    let (mut a, mut z) = ([Lane::<L>(0); 25], vec![]);
    for block in p.chunks(r) {
        for (i, &b) in block.iter().enumerate() { a[i >> L].0 ^= (b as u64) << (i % (1 << L)) }
        keccak_p(&mut a, 12 + 2 * L);
    }
    loop {
        z.extend((0..r).map(|i| bit(&a, i)));
        if z.len() >= d { z.truncate(d); return z }
        keccak_p(&mut a, 12 + 2 * L);
    }
}

fn width<const L: usize>(x: &mut u64) {
    let (b, rounds) = (25 << L, 12 + 2 * L);
    for nr in (1..=rounds + 2).chain([rounds + 6, rounds + 40]) {
        let mut a = [Lane::<L>(0); 25];
        for lane in &mut a { lane.0 = next(x) & mask(L) }
        let before = state(&a);
        for ir in rounds as i64 - nr as i64..0 { round(&mut a, ir) }
        keccak_p(&mut a, nr.min(rounds));
        println!("KECCAK-p {b} {nr} x{before} => x{}", state(&a));
        if nr == rounds { println!("KECCAK-f {b} x{before} => x{}", state(&a)) }
    }
    for r in [1, 2, 9, b / 2 + 1, b - 1] {
        for len in [0, r - 1, r.max(2) - 2, 2 * r + 3] {
            let (n, d) = ((0..len).map(|_| next(x) & 1 == 1).collect::<Vec<_>>(), (r + 1).min(300) + len % 3 * 7);
            println!("KECCAK {r} {} x{} {len} {d} => x{}", b - r, hex(&n), hex(&sponge::<L>(r, &n, d)));
        }
    }
}

fn main() {
    let x = &mut 0x9e3779b97f4a7c15;
    width::<0>(x); width::<1>(x); width::<2>(x); width::<3>(x); width::<4>(x); width::<5>(x); width::<6>(x);
}
