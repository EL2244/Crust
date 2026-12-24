//! Drawing secrets and erasing them.

use std::hint::black_box;
use std::io::{Error, ErrorKind};
use std::ops::{Deref, DerefMut};

/// An array on the heap that is erased when it is dropped. It cannot grow, so it is never copied.
pub struct Secret<T: Copy + Default>(Vec<T>);

impl<T: Copy + Default> Secret<T> {
    pub fn zeros(len: usize) -> Self {
        Self(vec![T::default(); len])
    }

    pub fn from_fn(len: usize, entry: impl FnMut(usize) -> T) -> Self {
        let mut entries = Vec::with_capacity(len);
        entries.extend((0..len).map(entry));
        Self(entries)
    }
}

impl<T: Copy + Default> Deref for Secret<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T: Copy + Default> DerefMut for Secret<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

impl<T: Copy + Default> Drop for Secret<T> {
    fn drop(&mut self) {
        self.0.fill(T::default());
        black_box(&mut self.0[..]);
    }
}

/// Runs `f`, and then erases 512 kB of stack, which is twice what the scheme needs.
pub fn with_clean_stack<T>(f: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn call<T>(f: impl FnOnce() -> T) -> T {
        f()
    }
    #[inline(never)]
    fn erase() {
        black_box(&mut [0u8; 1 << 19]);
    }
    let result = call(f);
    erase();
    result
}

/// 64 bytes from the operating system's generator.
pub fn fresh_words() -> [u64; 8] {
    extern "C" {
        fn getrandom(buffer: *mut u8, len: usize, flags: u32) -> isize;
    }
    let mut words = [0u64; 8];
    // SAFETY: the buffer has 64 bytes.
    while unsafe { getrandom(words.as_mut_ptr().cast(), 64, 0) } != 64 {
        assert_eq!(Error::last_os_error().kind(), ErrorKind::Interrupted);
    }
    words
}
