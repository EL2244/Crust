//! Helpers for handling secrets.
//!
//! They rely on [`black_box`] as an optimisation barrier. It is one with today's
//! LLVM backend, but the language does not promise so.

use std::hint::black_box;

use vrf_primitives::secret::erase;

/// All ones if `bit` is 1 and zero if it is 0, hidden from the optimiser so
/// that it does not become a branch.
#[inline]
pub fn mask(bit: u64) -> u64 {
    black_box(0_u64.wrapping_sub(bit))
}

/// All ones if `a` equals `b`, and zero otherwise.
pub fn equal_mask<const N: usize>(a: &[u64; N], b: &[u64; N]) -> u64 {
    let mut difference = 0;
    for i in 0..N {
        difference |= a[i] ^ b[i];
    }
    !mask((difference | 0_u64.wrapping_sub(difference)) >> 63)
}

/// A heap buffer that is erased when it is dropped. Its length is never changed.
pub struct SecretBuffer<T: Copy + Default>(pub Vec<T>);

impl<T: Copy + Default> SecretBuffer<T> {
    pub fn filled(value: T, len: usize) -> Self {
        Self(vec![value; len])
    }

    fn erase(&mut self) {
        erase(&mut self.0);
    }
}

impl<T: Copy + Default> Drop for SecretBuffer<T> {
    fn drop(&mut self) {
        self.erase();
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn secret_buffer_is_erased() {
        let mut buffer = super::SecretBuffer::filled(u64::MAX, 5);
        buffer.erase();
        assert_eq!(buffer.0, [0; 5]);
    }

    #[test]
    fn a_drop_erases() {
        let buffer = super::SecretBuffer::filled(u64::MAX, 20);
        assert!(crate::after_drop::zero(buffer, |b| &b.0));
    }
}
