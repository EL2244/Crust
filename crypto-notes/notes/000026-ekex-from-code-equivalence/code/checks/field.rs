// Boolean circuits for one addition and one multiplication in F_37.
// The program checks them on all inputs and prints their numbers of gates.
// A gate is an AND, OR or XOR of two wires; a negation is part of the gate next to it.
// A string of w bits with the value x stands for the field element x - (2^w - 1 - p)/2.
use std::ops::{BitAnd, BitOr, BitXor, Not};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static GATES: AtomicUsize = AtomicUsize::new(0);

/// A wire.
#[derive(Clone, Copy)]
pub struct B(bool);

fn gate(x: bool) -> B { GATES.fetch_add(1, Relaxed); B(x) }
impl BitAnd for B { type Output = B; fn bitand(self, y: B) -> B { gate(self.0 & y.0) } }
impl BitOr for B { type Output = B; fn bitor(self, y: B) -> B { gate(self.0 | y.0) } }
impl BitXor for B { type Output = B; fn bitxor(self, y: B) -> B { gate(self.0 ^ y.0) } }
impl Not for B { type Output = B; fn not(self) -> B { B(!self.0) } }

fn check<const W: usize>(p: usize, bound: usize, add: fn([B; W], [B; W]) -> [B; W], times: fn([B; W], [B; W]) -> [B; W]) {
    let wires = |x: usize| -> [B; W] { std::array::from_fn(|j| B(x >> j & 1 == 1)) };
    let value = |x: [B; W]| ((0..W).map(|j| (x[j].0 as usize) << j).sum::<usize>() + p - ((1 << W) - 1 - p) / 2) % p;
    let mut gates = 0;
    for (x, y) in (0..1 << 2 * W).map(|i| (wires(i), wires(i >> W))) {
        assert_eq!(value(add(x, y)), (value(x) + value(y)) % p);
        assert_eq!(value(times(x, y)), value(x) * value(y) % p);
        gates = gates.max(GATES.swap(0, Relaxed));
    }
    println!("p = {p}: a multiplication and an addition take {gates} gates (claim: at most {bound})");
    assert!(gates <= bound);
}

fn main() {
    check(37, 280, p37::add, |x, y| p37::product(&p37::left(x), &p37::right(y)));
    println!("PASS");
}

mod p37 {
    use super::B;
    type F = [B; 6];
    const LEFT: usize = 8;
    const RIGHT: usize = 8;
    /// x + y
    pub fn add(x: F, y: F) -> F {
        let g12 = !y[0] ^ x[0]; let g13 = y[4] ^ x[4]; let g14 = !y[3] ^ x[4]; let g15 = !g13 | g14; let g16 = x[5] ^ x[4]; let g17 = g15 ^ g16;
        let g18 = !g17 ^ y[5]; let g19 = !g12 ^ g18; let g20 = !y[5] ^ x[5]; let g21 = !g20 | !g17; let g22 = !g21 ^ g18; let g23 = g19 ^ x[0];
        let g24 = g23 & g12; let g25 = g24 ^ y[1]; let g26 = !g22 ^ g25; let g27 = !g26 ^ x[1]; let g28 = g24 & !g21; let g29 = !y[1] ^ x[1];
        let g30 = g29 & g26; let g31 = !g28 ^ g30; let g32 = !g31 ^ x[2]; let g33 = g32 ^ g18; let g34 = g33 ^ y[2]; let g35 = !y[3] ^ y[2];
        let g36 = y[2] ^ x[2]; let g37 = g36 & !g33; let g38 = g35 ^ g37; let g39 = !g30 | g24; let g40 = g39 & g21; let g41 = !g40 ^ x[3];
        let g42 = g38 ^ g41; let g43 = g22 ^ x[3]; let g44 = !g40 & g43; let g45 = g44 ^ x[3]; let g46 = g41 ^ y[3]; let g47 = g46 & g38;
        let g48 = !g47 ^ g13; let g49 = g45 ^ g48; let g50 = !g14 ^ y[4]; let g51 = !g50 ^ g45; let g52 = !g51 & g48; let g53 = !g52 ^ g50;
        [g19, !g27, g34, !g42, g49, !g53] }
    /// The left factor as a power of a generator.
    pub fn left(x: F) -> [B; LEFT] {
        let g6 = x[2] ^ x[0]; let g7 = x[5] ^ x[3]; let g8 = !x[5] ^ x[0]; let g9 = !g6 & g8; let g10 = g7 & !g9; let g11 = !g10 & g6;
        let g12 = !x[4] ^ x[1]; let g13 = x[4] ^ x[2]; let g14 = g13 & !g9; let g15 = !g12 ^ g14; let g16 = g11 | g15; let g17 = g6 ^ g16;
        let g18 = !g17 | g10; let g19 = !g18 | !g8; let g20 = !g10 ^ g19; let g21 = !g20 & g12; let g22 = g11 | g21; let g23 = g18 ^ g22;
        let g24 = !g23 ^ g17; let g25 = !g24 & g13; let g26 = g25 ^ g7; let g27 = !g26 & g16; let g28 = !g27 | !g15; let g29 = !g19 | g28;
        let g30 = g23 ^ g12; let g31 = g29 & !g30; let g32 = g19 & g14; let g33 = !g32 & g6; let g34 = g28 | !g21; let g35 = !g34 | !g24;
        let g36 = g32 ^ g26; let g37 = !g35 ^ g36; let g38 = g33 | !g37; let g39 = g30 & g38; let g40 = g27 | !g14; let g41 = !g39 ^ g40;
        let g42 = g31 ^ g41; let g43 = g34 & g37; let g44 = !g42 & g17; let g45 = g43 ^ g44; let g46 = g43 & g19; let g47 = g33 & !g12;
        let g48 = !g47 | g22; let g49 = g46 | g48; let g50 = g45 & g49; let g51 = g50 ^ g46; let g52 = g15 & g9; let g53 = g52 | !g35;
        let g54 = !g42 & g31; let g55 = g9 ^ x[1]; let g56 = !g55 ^ g47; let g57 = !g56 ^ g22; let g58 = !g54 & g57;
        [g42, !g31, !g41, g50, !g46, !g51, !g53, g58] }
    /// The right factor as a power of a generator.
    pub fn right(x: F) -> [B; RIGHT] {
        let g6 = !x[5] ^ x[0]; let g7 = x[5] ^ x[2]; let g8 = !g6 | g7; let g9 = !x[4] ^ x[0]; let g10 = !g6 & !g9; let g11 = g7 & g10;
        let g12 = g11 ^ g7; let g13 = x[5] ^ x[1]; let g14 = g13 | g9; let g15 = !g12 & g14; let g16 = g15 ^ x[2]; let g17 = g16 ^ x[3];
        let g18 = !g8 | !g17; let g19 = g18 ^ g6; let g20 = g19 ^ g11; let g21 = !g20 | !g15; let g22 = !g21 | g12; let g23 = g19 ^ g12;
        let g24 = !g23 | !g9; let g25 = !g22 ^ g24; let g26 = g25 | !g6; let g27 = !g26 & !g17; let g28 = g27 ^ g13; let g29 = !g28 ^ g9;
        let g30 = g29 ^ g12; let g31 = !g30 ^ g10; let g32 = !g31 & !g27; let g33 = !g32 & !g7; let g34 = !g33 ^ g25; let g35 = g31 & g19;
        let g36 = g35 ^ g25; let g37 = !g36 ^ g34; let g38 = !g33 ^ g26; let g39 = g30 | !g17; let g40 = g33 & g29; let g41 = !g40 ^ g21;
        let g42 = !g39 | g41; let g43 = !g42 ^ g37; let g44 = g43 ^ g19; let g45 = g38 | !g44; let g46 = !g45 & !g13; let g47 = !g27 & g6;
        let g48 = g46 ^ g47; let g49 = g48 ^ g43; let g50 = g11 | !g45; let g51 = !g37 ^ g28; let g52 = !g41 | g36; let g53 = !g21 ^ x[0];
        let g54 = !g53 ^ g23; let g55 = !g52 ^ g54; let g56 = g51 ^ g55; let g57 = !g36 | !g34; let g58 = g56 & g57;
        [!g34, !g37, !g36, !g48, !g49, g43, !g50, g58] }
    /// x y
    pub fn product(x: &[B; LEFT], y: &[B; RIGHT]) -> F {
        let g16 = y[2] & x[2]; let g17 = y[0] & x[0]; let g18 = g16 | !g17; let g19 = y[3] & x[3]; let g20 = !y[5] | !x[5]; let g21 = g19 ^ g20;
        let g22 = g18 & !g21; let g23 = y[4] | !x[4]; let g24 = !g23 ^ g20; let g25 = g22 ^ g24; let g26 = g25 ^ x[4]; let g27 = !g26 & !g18;
        let g28 = g27 ^ g21; let g29 = y[6] ^ x[6]; let g30 = !g29 & x[6]; let g31 = y[1] & x[1]; let g32 = !g31 ^ g17; let g33 = !g28 | !g32;
        let g34 = g29 & !g26; let g35 = !g31 ^ g16; let g36 = g35 ^ g32; let g37 = !g34 & !g36; let g38 = !g33 ^ g37; let g39 = !g30 ^ g38;
        let g40 = !g39 & g29; let g41 = !g40 & !g34; let g42 = g41 ^ g28; let g43 = g42 | !g28; let g44 = g36 & !g26; let g45 = g43 & g44;
        let g46 = g39 ^ y[7]; let g47 = g46 ^ x[7]; let g48 = !g43 ^ g29; let g49 = !g48 | g37; let g50 = g47 ^ g49; let g51 = g49 & g26;
        let g52 = g50 ^ g51; let g53 = g45 & !g28; let g54 = !g52 ^ g53; let g55 = !g48 | g32; let g56 = g40 ^ g55; let g57 = g54 ^ g56;
        let g58 = g45 ^ g57; let g59 = !g28 ^ g58; let g60 = g59 ^ g49; let g61 = g42 & !g32; let g62 = !g60 ^ g61; let g63 = g47 ^ g32;
        let g64 = !g58 ^ g35; let g65 = g59 ^ g34; let g66 = g65 ^ g37;
        [!g62, !g63, !g64, g60, g57, !g66] }
}
