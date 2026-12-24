//! All the unsafe code: secret memory, wiping and the vector instructions.
//! The modules keccak and mem are copies from the ShannonKEM crate, which does not export them.
#[cfg(target_endian = "big")]
compile_error!("little-endian targets only");

#[cfg(target_arch = "x86_64")]
mod keccak;
#[allow(clippy::precedence)]
mod mem;
#[cfg(target_arch = "x86_64")]
mod x86;
pub(crate) use mem::{release, Buf, Keep, Pod};

use crate::scheme::encryption::dot;
use crate::scheme::keccak::{permute, States};
use crate::Backend;

// SAFETY: integer types.
unsafe impl Pod for i16 {}
unsafe impl Pod for i32 {}

/// The same memory as narrower integers.
pub(crate) fn narrow<A: Pod, B: Pod>(x: &[A]) -> &[B] {
    const { assert!(size_of::<B>() <= size_of::<A>() && align_of::<B>() <= align_of::<A>()) };
    // SAFETY: the bytes are the same, they are aligned for B, and every bit pattern is a B.
    unsafe { core::slice::from_raw_parts(x.as_ptr().cast(), size_of_val(x) / size_of::<B>()) }
}
pub(crate) fn narrow_mut<A: Pod, B: Pod>(x: &mut [A]) -> &mut [B] {
    let len = narrow::<A, B>(x).len();
    // SAFETY: as above, and every bit pattern is an A.
    unsafe { core::slice::from_raw_parts_mut(x.as_mut_ptr().cast(), len) }
}

/// Overwrites with zeros by volatile writes, which the compiler may not remove.
pub(crate) fn wipe<T: Pod>(x: &mut [T]) {
    for p in x {
        // SAFETY: p is a valid, unique reference.
        unsafe { core::ptr::write_volatile(p, T::default()) }
    }
}

/// Zero, by a volatile read. A mask that is XORed with it is not known to be a mask, so the compiler has no ground to make a branch of it.
pub(crate) fn opaque_zero() -> u32 {
    static NIL: u32 = 0;
    // SAFETY: a read of an initialised static.
    unsafe { core::ptr::read_volatile(&NIL) }
}

/// Bytes of stack that `scrubbed` clears. A test checks that the LWE component stays far below.
pub(crate) const SCRUB: usize = 64 << 10;

/// Runs `f` in a frame of its own, then clears the scratch registers (x86-64 only) and the stack that it used, also in a panic.
pub(crate) fn scrubbed<R>(f: impl FnOnce() -> R) -> R {
    #[inline(never)]
    fn call<R>(f: impl FnOnce() -> R) -> R {
        f()
    }
    struct Scrub;
    impl Drop for Scrub {
        #[inline(never)]
        fn drop(&mut self) {
            #[cfg(target_arch = "x86_64")]
            x86::clear_registers();
            wipe(&mut [0u64; SCRUB / 8]);
        }
    }
    // The first feature check of a process saves registers on the stack. Made here, it does so in the part that is cleared.
    core::hint::black_box(Cpu::new(Backend::Avx512));
    let _scrub = Scrub;
    call(f)
}

/// An instruction set that this processor has: `Avx512`, `Avx2` or `Portable`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Cpu(Backend);
// SAFETY, for all calls below: the field is private, and `new` has checked every feature that the called function enables.
impl Cpu {
    /// The best one that is not above `limit`.
    pub(crate) fn new(limit: Backend) -> Cpu {
        match limit {
            #[cfg(target_arch = "x86_64")]
            _ if limit >= Backend::Avx512 && x86::has_avx512() => Cpu(Backend::Avx512),
            #[cfg(target_arch = "x86_64")]
            _ if limit >= Backend::Avx2 && x86::has_avx2() => Cpu(Backend::Avx2),
            _ => Cpu(Backend::Portable),
        }
    }
    /// Runs `f`, which is compiled for this instruction set if it is marked `inline(always)`.
    #[inline(always)]
    pub(crate) fn run<R>(self, f: impl FnOnce() -> R) -> R {
        match self.0 {
            #[cfg(target_arch = "x86_64")]
            Backend::Avx512 => unsafe { x86::with_avx512(f) },
            #[cfg(target_arch = "x86_64")]
            Backend::Avx2 => unsafe { x86::with_avx2(f) },
            _ => f(),
        }
    }
    #[inline(never)]
    pub(crate) fn keccak1(self, s: &mut [[u64; 1]; 25]) {
        match self.0 {
            #[cfg(target_arch = "x86_64")]
            Backend::Avx512 => unsafe { keccak::sponge(s.as_flattened_mut().try_into().unwrap(), &[[0; 136]], &mut []) },
            #[cfg(target_arch = "x86_64")]
            Backend::Avx2 => unsafe { x86::permute_avx2(s) },
            _ => permute(s),
        }
    }
    #[inline(never)]
    pub(crate) fn keccak8(self, s: &mut States) {
        match self.0 {
            // The states have the 1600 bytes that `wide` asks for.
            #[cfg(target_arch = "x86_64")]
            Backend::Avx512 => unsafe { keccak::wide(s.0.as_mut_ptr().cast(), 0) },
            #[cfg(target_arch = "x86_64")]
            Backend::Avx2 => unsafe { x86::permute_avx2(&mut s.0) },
            _ => permute(&mut s.0),
        }
    }
    /// Entry `[j][k]` is the inner product of `b[j]` and `a[k]`. The vectors have one length, a multiple of 32.
    pub(crate) fn dots(self, a: [&[i16]; 4], b: [&[i16]; 2]) -> [[i32; 4]; 2] {
        match self.0 {
            #[cfg(target_arch = "x86_64")]
            Backend::Avx512 => unsafe { x86::dots_avx512(a, b) },
            #[cfg(target_arch = "x86_64")]
            Backend::Avx2 => unsafe { x86::dots_avx2(a, b) },
            _ => b.map(|b| a.map(|a| dot(a, b))),
        }
    }
}
