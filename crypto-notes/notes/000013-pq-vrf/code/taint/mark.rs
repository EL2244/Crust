//! What the adapters tools/taint.rs share. run.py adds this file and tools/ct/ct.rs to a copy of the crate.

use crate::ct_h::ct_public;
use std::hint::black_box;
use std::panic::Location;
use std::sync::atomic::{AtomicPtr, Ordering::Relaxed};
use std::sync::RwLock;

static FIRST: AtomicPtr<u8> = AtomicPtr::new(std::ptr::null_mut());
static WITHHELD: RwLock<Option<&str>> = RwLock::new(None);

/// Adds a zero that carries the mark of the first byte of the inputs, which has to be secret.
fn hide(at: *mut u8, len: usize) {
    let first = FIRST.load(Relaxed);
    let zero = unsafe { black_box(*first) ^ black_box(*first) };
    for i in 0..len {
        unsafe { *at.add(i) ^= zero };
    }
}

/// Marks a value that holds no pointer as secret.
pub fn secret<T>(mut x: T) -> T {
    hide((&raw mut x).cast(), size_of::<T>());
    x
}

/// Marks the entries of a vector as secret.
pub fn secrets<T>(mut x: Vec<T>) -> Vec<T> {
    hide(x.as_mut_ptr().cast(), size_of_val(&x[..]));
    x
}

/// Marks memory as public, unless the caller's file is withheld.
#[track_caller]
pub fn public<T: ?Sized>(x: &T) {
    let caller = Location::caller().file();
    if !WITHHELD.read().unwrap().is_some_and(|file| caller.ends_with(file)) {
        unsafe { ct_public((&raw const *x).cast_mut().cast(), size_of_val(x)) };
    }
}

/// Marks a value as public.
#[track_caller]
pub fn release<T>(mut x: T) -> T {
    public(black_box(&mut x));
    x
}

/// From here to the end of the call, files whose path ends so release nothing.
pub fn withhold(file: &'static str) {
    *WITHHELD.write().unwrap() = Some(file);
}

/// The bytes from `at` on.
pub fn take<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    bytes[at..at + N].try_into().unwrap()
}

/// The length of a list of inputs such as "Key:17,seed:16".
pub const fn length(inputs: &[u8]) -> usize {
    let (mut sum, mut last, mut sized, mut i) = (0, 0, false, 0);
    while i < inputs.len() {
        match inputs[i] {
            b':' => sized = true,
            b',' => (sum, last, sized) = (sum + last, 0, false),
            digit if sized => last = 10 * last + (digit - b'0') as usize,
            _ => {}
        }
        i += 1;
    }
    sum + last
}

pub unsafe fn call(run: fn(&[u8]) -> Vec<u8>, len: usize, out: *mut u8, work: *const u8) -> i32 {
    FIRST.store(work.cast_mut(), Relaxed);
    *WITHHELD.write().unwrap() = None;
    let result = run(unsafe { std::slice::from_raw_parts(work, len) });
    unsafe { out.copy_from(result.as_ptr(), result.len().min(64)) };
    0
}

/// A planted leak: a function of this name branches on a byte, or indexes a table by it.
#[macro_export]
macro_rules! plant {
    (branch, $name:ident, $byte:expr) => {
        $crate::plant!($name, $byte, |x| if x == 7 { std::hint::black_box(x); })
    };
    (index, $name:ident, $byte:expr) => {
        $crate::plant!($name, $byte, |x| { std::hint::black_box(std::hint::black_box(&[0u8; 256])[x as usize]); })
    };
    ($name:ident, $byte:expr, $leak:expr) => {{
        #[inline(never)]
        fn $name(byte: u8) {
            std::hint::black_box(line!());
            ($leak)(std::hint::black_box(byte));
        }
        $name($byte as u8)
    }};
}

/// The operations of an adapter: functions from the inputs to an output, each with its list of inputs (ct.h).
#[macro_export]
macro_rules! operations {
    ($($name:ident $inputs:literal,)*) => {
        const fn text(bytes: &'static str) -> &'static std::ffi::CStr {
            match std::ffi::CStr::from_bytes_with_nul(bytes.as_bytes()) {
                Ok(text) => text,
                Err(_) => panic!(),
            }
        }
        static LIB: $crate::ct_h::Lib = $crate::ct_h::Lib::new(text(concat!(env!("CARGO_PKG_NAME"), "\0")), &[$({
            unsafe extern "C" fn run(_: &$crate::ct_h::Op, out: *mut u8, work: *const u8) -> i32 {
                unsafe { $crate::mark::call($name, const { $crate::mark::length($inputs.as_bytes()) }, out, work) }
            }
            $crate::ct_h::Op::new(text(concat!(env!("BUILD"), "\0")), text(concat!(stringify!($name), "\0")), text(concat!($inputs, "\0")), 64, run)
        }),*]);
        #[unsafe(no_mangle)]
        pub extern "C" fn ct_open(_: *const u8) -> &'static $crate::ct_h::Lib {
            &LIB
        }
    };
}
