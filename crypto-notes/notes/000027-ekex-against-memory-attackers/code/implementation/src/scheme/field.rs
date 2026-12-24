//! Arithmetic modulo a small prime, with no branch, division or table look-up on the values.

#[derive(Clone, Copy)]
pub(crate) struct Field {
    pub(crate) p: u8,
    /// The least square root of -1.
    pub(crate) io: u8,
    short: u16,
    long: u64,
}
impl Field {
    pub(crate) fn new(p: u8) -> Field {
        let io = (1..p).find(|x| (*x as u32 * *x as u32 + 1) % p as u32 == 0).unwrap();
        Field { p, io, short: (65536 / p as u32) as u16, long: (1 << 32) / p as u64 + 1 }
    }
    /// For x < 2^26.
    #[inline(always)]
    pub(crate) fn reduce(self, x: u32) -> u8 {
        (x - ((x as u64 * self.long) >> 32) as u32 * self.p as u32) as u8
    }
    /// For x < 2^16, in a form that vectorises.
    #[inline(always)]
    pub(crate) fn reduce16(self, x: u16) -> u16 {
        let r = x - ((x as u32 * self.short as u32) >> 16) as u16 * self.p as u16;
        r.min(r.wrapping_sub(self.p as u16))
    }
    #[inline(always)]
    pub(crate) fn add(self, x: u8, y: u8) -> u8 {
        (x + y).min((x + y).wrapping_sub(self.p))
    }
    #[inline(always)]
    pub(crate) fn neg(self, x: u8) -> u8 {
        (self.p - x).min(x.wrapping_neg())
    }
    /// -x if the mask is 255, x if it is 0.
    #[inline(always)]
    pub(crate) fn neg_if(self, mask: u8, x: u8) -> u8 {
        choose(mask, self.neg(x), x)
    }
    #[inline(always)]
    pub(crate) fn mul(self, x: u8, y: u8) -> u8 {
        self.reduce(x as u32 * y as u32)
    }
    /// x^(p-2)
    pub(crate) fn inverse(self, x: u8) -> u8 {
        (0..6).rev().fold(1, |r, i| if (self.p - 2) >> i & 1 == 1 { self.mul(self.mul(r, r), x) } else { self.mul(r, r) })
    }
    /// x += c y
    pub(crate) fn add_multiple(self, x: &mut [u8], c: u8, y: &[u8]) {
        crate::sys::add_multiple(self.p, x, c, y)
    }
    pub(crate) fn scale(self, x: &mut [u8], c: u8) {
        x.iter_mut().for_each(|x| *x = self.reduce16(c as u16 * *x as u16) as u8)
    }
    pub(crate) fn dot(self, x: &[u8], y: &[u8]) -> u8 {
        self.reduce(crate::sys::dot(x, y))
    }
}
/// x if the mask is 255, y if it is 0.
#[inline(always)]
pub(crate) fn choose(mask: u8, x: u8, y: u8) -> u8 {
    y ^ (x ^ y) & mask
}
/// 255 for zero and 0 for any other byte.
#[inline(always)]
pub(crate) fn zero(x: u8) -> u8 {
    core::hint::black_box(((core::hint::black_box(x) as u16).wrapping_sub(1) >> 8) as u8)
}
/// 255 for 1 and 0 for 0; the compiler does not see that it came from a bit.
#[inline(always)]
pub(crate) fn mask(bit: u8) -> u8 {
    core::hint::black_box(bit).wrapping_neg()
}
