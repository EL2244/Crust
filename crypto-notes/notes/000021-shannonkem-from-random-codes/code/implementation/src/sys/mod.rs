//! All the unsafe code of the crate: secret memory, system randomness, wiping, threads, and the vector instructions.
//! Nothing here knows the scheme.
#[cfg(target_endian = "big")]
compile_error!("little-endian targets only");

#[cfg(target_arch = "x86_64")]
mod avx512;
#[cfg(target_arch = "x86_64")]
pub(crate) mod base;
mod crew;
#[cfg(target_arch = "x86_64")]
mod keccak;
mod mem;
mod rand;
#[cfg(target_arch = "x86_64")]
mod regs;
pub(crate) use crew::{crew, hands, offer, processors};
pub(crate) use mem::{release, Buf, Keep, Pod};
pub(crate) use rand::{has_rdseed, rdseed, system_bytes, ticks};

use crate::scheme::lanes::{Job, Portable};
use crate::Backend;
use core::mem::transmute;
use core::sync::atomic::{compiler_fence, Ordering};

/// Overwrites with zeros by volatile writes, which the compiler may not remove.
pub(crate) fn wipe<T: Pod>(x: &mut [T]) {
    for p in x {
        // SAFETY: p is a valid, aligned, unique reference, and zero is a valid value of a Pod type.
        unsafe { core::ptr::write_volatile(p, T::default()) }
    }
    compiler_fence(Ordering::SeqCst);
}

pub(crate) fn bytes(x: &[u64]) -> &[u8] {
    // SAFETY: the same memory, and bytes need no alignment.
    unsafe { core::slice::from_raw_parts(x.as_ptr().cast(), 8 * x.len()) }
}

/// Zero, by a volatile read, so the compiler cannot know the value.
pub(crate) fn opaque_zero() -> u64 {
    static NIL: u64 = 0;
    // SAFETY: a read of an initialised static.
    unsafe { core::ptr::read_volatile(&NIL) }
}

/// The same slice, at an address that the compiler takes for new, so that it reads the values again.
#[inline(always)]
pub(crate) fn anew<T>(x: &[T]) -> &[T] {
    let mut p = x.as_ptr();
    // SAFETY: the assembly is empty, so p stays the address of x.
    unsafe {
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        core::arch::asm!("/* {0} */", inout(reg) p, options(nomem, nostack, preserves_flags));
        core::slice::from_raw_parts(p, x.len())
    }
}

/// A hint that the bytes at this address are needed soon.
#[inline(always)]
pub(crate) fn fetch(_at: usize) {
    // SAFETY: a prefetch reads nothing and cannot fault.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::x86_64::_mm_prefetch::<{ core::arch::x86_64::_MM_HINT_T1 }>(_at as *const i8)
    }
}

/// Bytes of stack that `scrubbed` clears. A test checks that no step goes deeper.
pub(crate) const SCRUB: usize = 64 << 10;

/// Runs `f` in a frame of its own, then clears the scratch registers (x86-64 only) and the stack it used.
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
            avx512::clear_registers();
            wipe(&mut [0u64; SCRUB / 8]);
        }
    }
    // The first feature check of a process saves registers on the stack. Made here, it does so in the part that is cleared.
    core::hint::black_box(best(Backend::Avx512) as u64);
    #[cfg(test)]
    if crate::tests::kem::bare() {
        return call(f);
    }
    let _scrub = Scrub;
    call(f)
}

macro_rules! cast {
    ($($f:ident: $a:ty => $b:ty;)*) => {$(
        #[inline(always)]
        pub(crate) fn $f(x: $a) -> $b {
            // SAFETY: both are arrays of integers of the same size.
            unsafe { transmute(x) }
        }
    )*};
}
cast! { as64: [u32; 16] => [u64; 8]; from64: [u64; 8] => [u32; 16]; }

/// The best backend of this processor that is not above `limit`.
pub(crate) fn best(limit: Backend) -> Backend {
    #[cfg(target_arch = "x86_64")]
    {
        if limit >= Backend::Avx512 && avx512::Avx512::new().is_some() {
            return Backend::Avx512;
        }
        if limit >= Backend::Avx2 && avx512::Avx2::new().is_some() {
            return Backend::Avx2;
        }
    }
    Backend::Portable
}

/// Runs a job on that back end.
pub(crate) fn dispatch<J: Job>(limit: Backend, job: J) -> J::Out {
    #[cfg(target_arch = "x86_64")]
    {
        if let (true, Some(s)) = (limit >= Backend::Avx512, avx512::Avx512::new()) {
            return job.run(s);
        }
        if let (true, Some(s)) = (limit >= Backend::Avx2, avx512::Avx2::new()) {
            return job.run(s);
        }
    }
    job.run(Portable::new())
}
