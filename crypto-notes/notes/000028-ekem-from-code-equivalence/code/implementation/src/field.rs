//! Arithmetic modulo a small prime, with no branch, division or table look-up on the values. A mask is 0 or 255.
use crate::sys::hide;

#[derive(Clone, Copy)]
pub struct Field {
    pub p: u8,
    /// The least square root of -1 (iota in the paper), and 1/2.
    pub al: u8,
    pub half: u8,
    short: u16,
    long: u64,
}
impl Field {
    pub const fn new(p: u8) -> Field {
        let mut al = 1;
        while (al * al + 1) % p as u32 != 0 {
            al += 1
        }
        Field { p, al: al as u8, half: p / 2 + 1, short: (65536 / p as u32) as u16, long: (1 << 22) / p as u64 + 1 }
    }
    /// The quotient and the remainder of x divided by p.
    #[inline(always)]
    pub fn divide(self, x: u16) -> (u16, u8) {
        let q = (x as u64 * self.long >> 22) as u16;
        (q, (x - q * self.p as u16) as u8)
    }
    #[inline(always)]
    pub fn reduce(self, x: u16) -> u8 {
        let r = x - ((x as u32 * self.short as u32) >> 16) as u16 * self.p as u16;
        r.min(r.wrapping_sub(self.p as u16)) as u8
    }
    #[inline(always)]
    pub fn add(self, x: u8, y: u8) -> u8 {
        (x + y).min((x + y).wrapping_sub(self.p))
    }
    #[inline(always)]
    pub fn neg(self, x: u8) -> u8 {
        (self.p - x).min(x.wrapping_neg())
    }
    #[inline(always)]
    pub fn mul(self, x: u8, y: u8) -> u8 {
        self.reduce(x as u16 * y as u16)
    }
    /// x^(p-2)
    pub fn inverse(self, x: u8) -> u8 {
        (0..6).rev().fold(1, |r, i| if (self.p - 2) >> i & 1 == 1 { self.mul(self.mul(r, r), x) } else { self.mul(r, r) })
    }
    pub fn times(self, c: u8, x: &[u8]) -> Vec<u8> {
        x.iter().map(|&x| self.mul(c, x)).collect()
    }
    pub fn negs(self, x: &[u8]) -> Vec<u8> {
        x.iter().map(|&x| self.neg(x)).collect()
    }
    /// a * x + b * y
    pub fn sum(self, a: u8, x: &[u8], b: u8, y: &[u8]) -> Vec<u8> {
        x.iter().zip(y).map(|(&x, &y)| self.reduce(a as u16 * x as u16 + b as u16 * y as u16)).collect()
    }
}
/// A mask that is set if x is 0.
#[inline(always)]
pub fn zero(x: usize) -> u8 {
    hide(((x | x.wrapping_neg()) >> 63).wrapping_sub(1)) as u8
}
/// A mask that is set if the two strings are equal.
pub fn same(a: &[u8], b: &[u8]) -> u8 {
    assert!(a.len() == b.len());
    zero(a.iter().zip(b).fold(0, |d, (x, y)| d | x ^ y) as usize)
}
/// x where the mask is set, else y.
pub fn choose(mask: u8, x: &[u8], y: &[u8]) -> Vec<u8> {
    x.iter().zip(y).map(|(x, y)| y ^ (x ^ y) & mask).collect()
}
