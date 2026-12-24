//! Erasure of secrets. Registers, swap and the kernel's copies are not erased.
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;

/// Zeroes every block when it is freed or moved. The "wipe" feature installs it for the whole program.
pub struct Wiping;

#[cfg(feature = "wipe")]
#[global_allocator]
static ALLOCATOR: Wiping = Wiping;

unsafe impl GlobalAlloc for Wiping {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        block.write_bytes(0, layout.size());
        System.dealloc(black_box(block), layout)
    }
}

/// Does the work, then zeroes the 256 KiB of stack below the caller.
pub fn stack_after<T>(work: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn below<T>(work: impl FnOnce() -> T) -> T {
        work()
    }
    let result = below(work);
    if cfg!(feature = "wipe") {
        below(|| _ = black_box(&mut [0u8; 1 << 18]));
    }
    result
}
