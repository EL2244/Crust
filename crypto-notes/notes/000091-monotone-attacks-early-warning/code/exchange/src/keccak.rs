//! SHAKE256, and the Keccak permutation on one state or on eight at once.
use std::array::from_fn;

pub trait Lane: Copy {
    fn splat(x: u64) -> Self;
    fn xor3(self, b: Self, c: Self) -> Self;
    fn chi(self, b: Self, c: Self) -> Self;
    fn rotate(self, n: u32) -> Self;
}

impl Lane for u64 {
    #[inline(always)]
    fn splat(x: u64) -> Self {
        x
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        self ^ b ^ c
    }
    #[inline(always)]
    fn chi(self, b: Self, c: Self) -> Self {
        self ^ (!b & c)
    }
    #[inline(always)]
    fn rotate(self, n: u32) -> Self {
        self.rotate_left(n)
    }
}

#[cfg(target_feature = "avx512f")]
mod eight {
    use std::arch::x86_64::*;
    pub type Eight = __m512i;
    impl super::Lane for Eight {
        #[inline(always)]
        fn splat(x: u64) -> Self {
            unsafe { _mm512_set1_epi64(x as i64) }
        }
        #[inline(always)]
        fn xor3(self, b: Self, c: Self) -> Self {
            unsafe { _mm512_ternarylogic_epi64(self, b, c, 0x96) }
        }
        #[inline(always)]
        fn chi(self, b: Self, c: Self) -> Self {
            unsafe { _mm512_ternarylogic_epi64(self, b, c, 0xd2) }
        }
        #[inline(always)]
        fn rotate(self, n: u32) -> Self {
            unsafe { _mm512_rolv_epi64(self, Self::splat(n as u64)) }
        }
    }
}
#[cfg(not(target_feature = "avx512f"))]
mod eight {
    use std::array::from_fn;
    pub type Eight = [u64; 8];
    impl super::Lane for Eight {
        #[inline(always)]
        fn splat(x: u64) -> Self {
            [x; 8]
        }
        #[inline(always)]
        fn xor3(self, b: Self, c: Self) -> Self {
            from_fn(|i| self[i].xor3(b[i], c[i]))
        }
        #[inline(always)]
        fn chi(self, b: Self, c: Self) -> Self {
            from_fn(|i| self[i].chi(b[i], c[i]))
        }
        #[inline(always)]
        fn rotate(self, n: u32) -> Self {
            from_fn(|i| self[i].rotate(n))
        }
    }
}
pub use eight::Eight;

const ROTATIONS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
const CONSTANTS: [u64; 24] = {
    let (mut out, mut lfsr, mut i) = ([0; 24], 1u8, 0);
    while i < 24 * 7 {
        out[i / 7] |= ((lfsr & 1) as u64) << ((1 << (i % 7)) - 1);
        lfsr = (lfsr << 1) ^ ((lfsr >> 7) * 0x71);
        i += 1;
    }
    out
};

/// A loop over 0..5 that is always unrolled.
macro_rules! five {
    ($i:ident, $body:expr) => {{ five!(@ $i, $body, 0 1 2 3 4); }};
    (@ $i:ident, $body:expr, $($n:literal)*) => { $({ let $i: usize = $n; $body; })* };
}

#[inline(always)]
pub fn permute<L: Lane>(mut a: [L; 25]) -> [L; 25] {
    for &constant in &CONSTANTS {
        let (mut b, mut c) = (a, [a[0]; 5]);
        five!(x, c[x] = a[x].xor3(a[x + 5], a[x + 10]).xor3(a[x + 15], a[x + 20]));
        five!(x, {
            let (left, right) = (c[(x + 4) % 5], c[(x + 1) % 5].rotate(1));
            five!(y, b[y + (2 * x + 3 * y) % 5 * 5] = a[x + 5 * y].xor3(left, right).rotate(ROTATIONS[x + 5 * y]))
        });
        five!(y, five!(x, a[x + 5 * y] = b[x + 5 * y].chi(b[(x + 1) % 5 + 5 * y], b[(x + 2) % 5 + 5 * y])));
        a[0] = a[0].xor3(L::splat(constant), L::splat(0));
    }
    a
}

/// The output of SHAKE256, read eight bytes at a time.
pub struct Stream {
    state: [u64; 25],
    used: usize,
}

impl Stream {
    pub fn new(mut input: Vec<u8>) -> Self {
        input.push(0x1f);
        input.resize(input.len().next_multiple_of(136), 0);
        *input.last_mut().unwrap() |= 0x80;
        let mut state = [0; 25];
        for block in input.chunks_exact(136) {
            for (lane, bytes) in state.iter_mut().zip(block.chunks_exact(8)) {
                *lane ^= u64::from_le_bytes(bytes.try_into().unwrap());
            }
            state = permute(state);
        }
        Stream { state, used: 0 }
    }

    pub fn word(&mut self) -> u64 {
        if self.used == 17 {
            (self.state, self.used) = (permute(self.state), 0);
        }
        self.used += 1;
        self.state[self.used - 1]
    }

    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        assert!(n % 8 == 0);
        (0..n / 8).flat_map(|_| self.word().to_le_bytes()).collect()
    }

    /// floor(n x / 2^384) for the next 48 bytes x. There is no rejection, so the time is fixed.
    pub fn below(&mut self, n: u32) -> u32 {
        let x: [u64; 6] = from_fn(|_| self.word());
        x.iter().fold(0, |carry, &limb| (limb as u128 * n as u128 + carry) >> 64) as u32
    }
}
