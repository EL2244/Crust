//! Zeroed memory for secrets, wiped on drop. On Linux it is locked in RAM and left out of core dumps.
use crate::{Error, Memory};
use core::ops::{Deref, DerefMut};

/// Integer types, for which every bit pattern is valid and `default` is zero.
///
/// # Safety
/// Implement only for such types, of alignment at most 64.
pub(crate) unsafe trait Pod: Copy + Default {}
unsafe impl Pod for u8 {}
unsafe impl Pod for u16 {}
unsafe impl Pod for u32 {}
unsafe impl Pod for u64 {}

/// What a forked child finds in the buffer.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Keep {
    AcrossFork,
    ZeroInChild,
}

pub(crate) struct Buf<T: Pod> {
    p: *mut T,
    n: usize,
}
// SAFETY: Buf owns its memory, as a Box<[T]> does.
unsafe impl<T: Pod> Send for Buf<T> {}
unsafe impl<T: Pod> Sync for Buf<T> {}

impl<T: Pod> Buf<T> {
    fn bytes(n: usize) -> usize {
        (n * size_of::<T>() + 64) & !63
    }
    pub(crate) fn new(n: usize, memory: Memory, keep: Keep) -> Result<Self, Error> {
        assert!(n < 1 << 27);
        let (p, guarded) = os::get(Self::bytes(n), keep);
        if p.is_null() {
            return Err(Error::Memory);
        }
        let b = Buf { p: p.cast(), n };
        if guarded || memory == Memory::BestEffort {
            Ok(b)
        } else {
            Err(Error::Memory)
        }
    }
}
impl<T: Pod> Deref for Buf<T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        // SAFETY: p holds n initialised, aligned values for as long as self lives.
        unsafe { core::slice::from_raw_parts(self.p, self.n) }
    }
}
impl<T: Pod> DerefMut for Buf<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [T] {
        // SAFETY: as above, and self is borrowed uniquely.
        unsafe { core::slice::from_raw_parts_mut(self.p, self.n) }
    }
}
impl<T: Pod> Drop for Buf<T> {
    fn drop(&mut self) {
        let n = Self::bytes(self.n);
        // SAFETY: p came from os::get with this size; it is not used again.
        unsafe { os::put(self.p.cast(), n) }
    }
}

pub(crate) use os::release;
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod os {
    use super::Keep;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::*};
    use std::sync::OnceLock;
    extern "C" {
        fn mmap(p: *mut u8, n: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
        fn munmap(p: *mut u8, n: usize) -> i32;
        fn madvise(p: *mut u8, n: usize, advice: i32) -> i32;
        fn mlock2(p: *const u8, n: usize, on_fault: u32) -> i32;
        fn getpagesize() -> i32;
        fn munlock(p: *const u8, n: usize) -> i32;
    }
    const READ_WRITE: i32 = 3;
    const PRIVATE_ANONYMOUS: i32 = 0x22;
    const DONTNEED: i32 = 4;
    const DONTDUMP: i32 = 16;
    const WIPEONFORK: i32 = 18;
    const POPULATE: i32 = 23;
    fn map(n: usize, keep: Keep) -> (*mut u8, bool) {
        // SAFETY: a fresh anonymous mapping; the later calls act on that mapping only.
        unsafe {
            let p = mmap(core::ptr::null_mut(), n, READ_WRITE, PRIVATE_ANONYMOUS, -1, 0);
            if p as isize == -1 {
                return (core::ptr::null_mut(), false);
            }
            let fork = if keep == Keep::ZeroInChild { madvise(p, n, WIPEONFORK) } else { 0 };
            (p, fork | madvise(p, n, DONTDUMP) == 0)
        }
    }
    /// Working memory comes from one mapping, whose pages stay in place from one step to the next. Pages not in use hold zeros.
    const ROOM: usize = 32 << 20;
    static USED: [AtomicBool; ROOM / 4096] = [const { AtomicBool::new(false) }; ROOM / 4096];
    /// The address of the mapping and the size of a page.
    static START: OnceLock<Option<[usize; 2]>> = OnceLock::new();
    /// The address up to which pages should be in place.
    static WARM: AtomicUsize = AtomicUsize::new(0);
    /// Runs `f` on the marks of the pages, under a lock in page 0, which a forked child finds open.
    fn in_turn<R>([start, page]: [usize; 2], f: impl FnOnce(&[AtomicBool]) -> R) -> R {
        // SAFETY: page 0 has no other use.
        let turn = unsafe { AtomicBool::from_ptr(start as *mut bool) };
        while turn.swap(true, Acquire) {
            std::thread::yield_now()
        }
        let x = f(&USED[..ROOM / page]);
        turn.store(false, Release);
        x
    }
    fn lend(n: usize) -> Option<*mut u8> {
        let [start, page] = (*START.get_or_init(|| {
            let (p, guarded) = map(ROOM, Keep::ZeroInChild);
            USED[0].store(true, Relaxed);
            // SAFETY: the mapping is not used if it is dropped.
            unsafe {
                if guarded {
                    Some([p as usize, getpagesize().max(4096) as usize])
                } else {
                    (munmap(p, ROOM * !p.is_null() as usize), None).1
                }
            }
        }))?;
        in_turn([start, page], |used| {
            let (pages, mut run) = (n.div_ceil(page), 0);
            let end = 1 + used.iter().position(|x| {
                run = if x.load(Acquire) { 0 } else { run + 1 };
                run == pages
            })?;
            used[end - pages..end].iter().for_each(|x| x.store(true, Relaxed));
            Some((start + (end - pages) * page) as *mut u8)
        })
    }
    /// Unlocks the pages that are not in use, and gives them back to the system.
    pub(crate) fn release() {
        let Some(&Some([start, page])) = START.get() else { return };
        in_turn([start, page], |used| {
            let mut at = start;
            WARM.store(0, Relaxed);
            for n in used.split(|x| x.load(Acquire)).map(|free| free.len() * page) {
                if n > 0 {
                    // SAFETY: these pages of the mapping are not lent, and read as zeros afterwards.
                    unsafe { (munlock(at as *mut u8, n), madvise(at as *mut u8, n, DONTNEED)) };
                }
                at += n + page;
            }
        })
    }
    /// Zeroed pages or null, and whether every protection was granted.
    pub(super) fn get(n: usize, keep: Keep) -> (*mut u8, bool) {
        let lent = if keep == Keep::ZeroInChild { lend(n) } else { None };
        let (p, guarded) = lent.map_or_else(|| map(n, keep), |p| (p, true));
        // SAFETY: locking changes no byte. Pages that are lent are locked as they are touched, so that locking them again is quick.
        let lock = || unsafe { mlock2(p, n, lent.is_some() as u32) == 0 };
        let locked = !p.is_null() && (lock() || (release(), lock()).1);
        if lent.is_some() && WARM.fetch_max(p as usize + n, Relaxed) < p as usize + n {
            // SAFETY: as above; new pages come faster all at once.
            unsafe { madvise(p, n, POPULATE) };
        }
        (p, locked && guarded)
    }
    /// Wipes and takes back memory from get.
    pub(super) unsafe fn put(p: *mut u8, n: usize) {
        // SAFETY: the caller owns these bytes. The empty block may read them, so the writes stay.
        unsafe {
            p.write_bytes(0, n);
            core::arch::asm!("/* {0} */", in(reg) p, options(readonly, nostack, preserves_flags));
        }
        match START.get() {
            Some(&Some([start, page])) if (p as usize).wrapping_sub(start) < ROOM => {
                USED[(p as usize - start) / page..][..n.div_ceil(page)].iter().for_each(|x| x.store(false, Release))
            }
            // SAFETY: a mapping of its own.
            _ => unsafe { _ = munmap(p, n) },
        }
    }
}
#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
mod os {
    use std::alloc::{alloc_zeroed, dealloc, Layout};
    pub(crate) fn release() {}
    pub(super) fn get(n: usize, _: super::Keep) -> (*mut u8, bool) {
        // SAFETY: n is not zero.
        (unsafe { alloc_zeroed(Layout::from_size_align(n, 64).unwrap()) }, false)
    }
    pub(super) unsafe fn put(p: *mut u8, n: usize) {
        // SAFETY: the caller passes a block made by get with this size.
        unsafe {
            crate::sys::wipe(core::slice::from_raw_parts_mut(p.cast::<u64>(), n / 8));
            dealloc(p, Layout::from_size_align(n, 64).unwrap())
        }
    }
}
