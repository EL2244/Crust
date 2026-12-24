//! All the unsafe code of the crate: aligned matrices, wiping, system randomness and the vector kernels.
//! Nothing here knows the scheme.
#[cfg(target_endian = "big")]
compile_error!("little-endian targets only");

use std::alloc::{GlobalAlloc, Layout, System};

mod rand;
pub(crate) use rand::{has_rdseed, rdseed, system_bytes};

#[cfg(all(target_feature = "avx512vnni", target_feature = "avx512bw", target_feature = "avx512dq", not(feature = "portable")))]
#[path = "avx512.rs"]
mod kernels;
#[cfg(not(all(target_feature = "avx512vnni", target_feature = "avx512bw", target_feature = "avx512dq", not(feature = "portable"))))]
#[path = "portable.rs"]
mod kernels;
pub(crate) use kernels::*;

/// Overwrites with zeros in a way that the compiler may not remove.
pub(crate) fn wipe<T: Copy + Default>(x: &mut [T]) {
    x.fill(T::default());
    core::hint::black_box(x);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line([u8; 64]);
impl Default for Line {
    fn default() -> Line {
        Line([0; 64])
    }
}

/// A row index that reads as a row of zeros and takes writes that are thrown away.
pub(crate) const NONE: u32 = u32::MAX;

/// A matrix of bytes with rows on 64-byte boundaries. The memory is reused and is wiped on drop.
#[derive(Default)]
pub(crate) struct Mat {
    lines: Vec<Line>,
    rows: usize,
    stride: usize,
}
impl Mat {
    /// Sets the shape. The contents are whatever was there.
    pub(crate) fn shape(&mut self, rows: usize, columns: usize) {
        let per_row = columns.div_ceil(64) | 1;
        let need = (rows + 2) * per_row + 1;
        if need > self.lines.len() {
            wipe(&mut self.lines);
            self.lines = vec![Line::default(); need + need / 8];
        }
        (self.rows, self.stride) = (rows, 64 * per_row);
        self.lines[rows * per_row..(rows + 1) * per_row].fill(Line::default());
    }
    fn bytes(&self) -> &[u8] {
        // SAFETY: a Line is 64 initialised bytes.
        unsafe { core::slice::from_raw_parts(self.lines.as_ptr().cast(), 64 * self.lines.len()) }
    }
    fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: as above, and self is borrowed uniquely.
        unsafe { core::slice::from_raw_parts_mut(self.lines.as_mut_ptr().cast(), 64 * self.lines.len()) }
    }
    /// Offsets of a row to read and of a row to write.
    fn read_at(&self, i: u32) -> usize {
        assert!(i == NONE || (i as usize) < self.rows);
        (i as usize).min(self.rows) * self.stride
    }
    fn write_at(&self, i: u32) -> usize {
        assert!(i == NONE || (i as usize) < self.rows);
        (i as usize).min(self.rows + 1) * self.stride
    }
    /// The whole row, with its padding.
    pub(crate) fn row(&self, i: usize) -> &[u8] {
        &self.bytes()[self.read_at(i as u32)..][..self.stride]
    }
    pub(crate) fn row_mut(&mut self, i: usize) -> &mut [u8] {
        let (at, n) = (self.write_at(i as u32), self.stride);
        &mut self.bytes_mut()[at..][..n]
    }
    /// Two different rows.
    pub(crate) fn pair(&mut self, i: usize, j: usize) -> (&mut [u8], &mut [u8]) {
        let ([i, j], n) = ([i, j].map(|i| self.write_at(i as u32)), self.stride);
        self.bytes_mut().get_disjoint_mut([i..i + n, j..j + n]).unwrap().into()
    }
    /// A matrix of zeros with no room to grow.
    pub(crate) fn exact(rows: usize, columns: usize) -> Mat {
        let per_row = columns.div_ceil(64) | 1;
        Mat { lines: vec![Line::default(); (rows + 2) * per_row + 1], rows, stride: 64 * per_row }
    }
}
impl Drop for Mat {
    fn drop(&mut self) {
        wipe(&mut self.lines)
    }
}

/// Some rows of a matrix, from a column on.
#[derive(Clone, Copy)]
pub(crate) struct Rows<'a>(pub &'a Mat, pub &'a [u32], pub usize);

/// What a product is added to or subtracted from.
#[derive(Clone, Copy)]
pub(crate) enum Base<'a> {
    Zero,
    Same,
    Other(&'a Mat, &'a [u32]),
}

/// The right factor of a product, in the layout that the kernel reads.
#[derive(Default)]
pub(crate) struct Packed {
    m: Mat,
    inner: usize,
    columns: usize,
    /// Multiply-adds done so far.
    pub(crate) work: u64,
}

impl Packed {
    /// Keeps the first columns only, up to a multiple of 64.
    pub(crate) fn narrow(&mut self, columns: usize) {
        self.columns = self.columns.min(columns.next_multiple_of(64))
    }
}

/// Processor time of this process in seconds, and its peak memory in bytes.
pub(crate) fn usage() -> (f64, u64) {
    extern "C" {
        fn getrusage(who: i32, out: *mut i64) -> i32;
    }
    let mut r = [0i64; 18];
    // SAFETY: struct rusage is 18 words on 64-bit Linux.
    unsafe { getrusage(0, r.as_mut_ptr()) };
    ((r[0] + r[2]) as f64 + (r[1] + r[3]) as f64 / 1e6, r[4] as u64 * 1024)
}

/// The system's allocator, with every block overwritten before it is freed. A program selects it with `#[global_allocator]`.
pub struct WipingAllocator;
// SAFETY: the calls go to the system's allocator; a block is written only while its caller still owns it.
unsafe impl GlobalAlloc for WipingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        p.write_bytes(0, layout.size());
        System.dealloc(core::hint::black_box(p), layout)
    }
}

/// Forbids core dumps of this process and attaching to it (Linux).
pub fn forbid_dumps() -> bool {
    extern "C" {
        fn prctl(option: i32, a: u64, b: u64, c: u64, d: u64) -> i32;
    }
    // SAFETY: PR_SET_DUMPABLE takes numbers only.
    unsafe { prctl(4, 0, 0, 0, 0) == 0 }
}
