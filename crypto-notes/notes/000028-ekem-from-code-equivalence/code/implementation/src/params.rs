//! The parameters and the lengths of keys and ciphertexts.
use crate::{field::Field, sys::os_bytes, wire::size};

/// A parameter set. There is one, apart from the small sets of a test build.
#[derive(Clone, Copy)]
pub struct Params {
    pub(crate) f: Field,
    /// A byte that names the set in public keys and hash inputs.
    pub(crate) set: u8,
    /// h and w are as in the paper, ka is kappa, and slack is the number of extra integers that Expand reads.
    pub(crate) h: usize,
    pub(crate) w: usize,
    pub(crate) ka: usize,
    pub(crate) slack: usize,
    #[cfg(feature = "testing")]
    test: (Option<u64>, bool, Option<u8>),
}
impl Params {
    /// The parameters of eKEM.
    pub fn ekem() -> Params {
        Params {
            f: Field::new(37),
            set: 56,
            h: 6314,
            w: 1600,
            ka: 99,
            slack: 4096,
            #[cfg(feature = "testing")]
            test: (None, false, None),
        }
    }
    /// h, w, G, h+w and R.
    pub(crate) fn sizes(&self) -> [usize; 5] {
        [self.h, self.w, 2 * self.w, self.h + self.w, self.h + 2 * self.w]
    }
    /// The numbers of bits and symbols in the encodings of (C_1, t_1), Delta, (V, tau, tau-bar) and (Gamma, s).
    pub(crate) fn objects(&self) -> [(usize, usize); 4] {
        let [h, _, g, k, r] = self.sizes();
        [(k, h * (h - 1) / 2 + h * g + r), (g, g * (g - 1) / 2), (2 * g, g * (g + 2)), (g, g * (g + 3) / 2)]
    }
    /// Bytes of a public key.
    pub fn public_len(&self) -> usize {
        66 + size(self.objects()[0])
    }
    /// Bytes of a secret key.
    pub fn secret_len(&self) -> usize {
        self.public_len() + 64 + size(self.objects()[1])
    }
    /// Bytes of a ciphertext.
    pub fn text_len(&self) -> usize {
        size(self.objects()[2]) + size(self.objects()[3]) + 272
    }
}
#[cfg(not(feature = "testing"))]
impl Params {
    pub(crate) fn fresh(&self) -> Vec<u8> {
        os_bytes(64)
    }
    pub(crate) fn leak(&self, _: &[u8]) {}
    pub(crate) fn open<'a>(&self, x: &'a mut [u8]) -> &'a [u8] {
        x
    }
}
#[cfg(feature = "testing")]
impl Params {
    /// A test set, optionally with a fixed seed and with a deliberate leak (a table look-up indexed by secret bytes).
    pub fn toy([p, n, w, ka, set, slack]: [usize; 6], seed: Option<u64>, leak: bool) -> Params {
        assert!([5, 13, 17, 29, 37].contains(&p) && n % 2 == 0 && n < 65535 && 8 * w < 65535 && ka % 3 == 0 && ka <= w.min(99));
        Params { f: Field::new(p as u8), set: set as u8, h: n / 2, w, ka, slack, test: (seed, leak, None) }
    }
    /// Optionally fills sigma in KeyGen, and the id that Encaps passes to Coins, with a chosen byte.
    pub fn with(self, open: Option<u8>) -> Params {
        Params { test: (self.test.0, self.test.1, open), ..self }
    }
    pub(crate) fn open<'a>(&self, x: &'a mut [u8]) -> &'a [u8] {
        self.test.2.iter().for_each(|b| x.fill(*b));
        x
    }
    pub(crate) fn fresh(&self) -> Vec<u8> {
        self.test.0.map_or_else(|| os_bytes(64), |x| [&x.to_le_bytes()[..], &[0; 56]].concat())
    }
    /// The deliberate leak. An argument of two masks (this system has one solution; K' has been found) is also printed.
    pub(crate) fn leak(&self, secret: &[u8]) {
        if let ([one, found], true) = (secret, self.test.1) {
            eprint!("{} ", (one & 1) + (found & 2))
        }
        for &x in secret.iter().filter(|_| self.test.1) {
            std::hint::black_box(std::hint::black_box(&[0u8; 256])[x as usize]);
        }
    }
}
