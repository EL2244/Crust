//! Whether a call runs under `set_flags!`, for the crates' tests on x86-64 Linux. A timer interrupts the call, and
//! the handler reads MXCSR in the state that the kernel saved.
#![allow(unsafe_code)]

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

static SAMPLES: [AtomicU32; 2] = [const { AtomicU32::new(0) }; 2];

unsafe extern "C" {
    fn signal(number: i32, handler: extern "C" fn(i32, usize, *const *const u32)) -> usize;
    fn setitimer(timer: i32, new: &[i64; 4], old: usize) -> i32;
}

extern "C" fn sample(_: i32, _: usize, context: *const *const u32) {
    // SAFETY: word 28 of a ucontext_t points to the saved registers of the FPU, with MXCSR at byte 24.
    let mxcsr = unsafe { *(*context.add(28)).add(6) };
    SAMPLES[(mxcsr == 0x1fbf) as usize].fetch_add(1, Relaxed);
}

/// Whether nine samples in ten find the flags set.
pub fn set_in<T>(call: impl FnMut() -> T) -> bool {
    let [clear, set] = samples(call);
    set >= 9 * clear
}

/// Repeats the call for 40 samples or more, and counts those with the flags clear and set. No other thread may run.
pub fn samples<T>(mut call: impl FnMut() -> T) -> [u32; 2] {
    let count = || SAMPLES.each_ref().map(|x| x.load(Relaxed));
    let (mut kept, [clear, set]) = (Vec::new(), count());
    // SAFETY: this is ITIMER_VIRTUAL, with an interval and a first value.
    let timer = |microseconds| unsafe { setitimer(1, &[0, microseconds, 0, microseconds], 0) };
    // SAFETY: this is SIGVTALRM, and the handler touches atomics alone.
    unsafe { signal(26, sample) };
    timer(1000);
    while count()[0] + count()[1] < clear + set + 40 {
        kept.push(call());
    }
    timer(0);
    [count()[0] - clear, count()[1] - set]
}
