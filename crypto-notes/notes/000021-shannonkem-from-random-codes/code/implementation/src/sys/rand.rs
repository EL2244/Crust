//! Raw sources of randomness.

/// Fills `out` (at most 256 bytes) from the system generator, waiting until it is seeded.
#[cfg(target_os = "linux")]
pub(crate) fn system_bytes(out: &mut [u8]) -> bool {
    extern "C" {
        fn getrandom(p: *mut u8, n: usize, flags: u32) -> isize;
    }
    loop {
        // SAFETY: out is valid for writes of its length.
        let got = unsafe { getrandom(out.as_mut_ptr(), out.len(), 0) };
        if got == out.len() as isize {
            return true;
        }
        if got >= 0 || std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
            return false;
        }
    }
}
#[cfg(not(target_os = "linux"))]
pub(crate) fn system_bytes(out: &mut [u8]) -> bool {
    use std::io::Read;
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(out)).is_ok()
}

#[cfg(target_arch = "x86_64")]
mod cpu {
    use core::arch::x86_64::*;
    pub(crate) fn has_rdseed() -> bool {
        is_x86_feature_detected!("rdseed")
    }
    /// One attempt at RDSEED.
    pub(crate) fn rdseed(x: &mut u64) -> bool {
        // SAFETY: the instruction was detected.
        has_rdseed() && unsafe { _rdseed64_step(x) } == 1
    }
    pub(crate) fn ticks() -> u64 {
        // SAFETY: every x86-64 processor has RDTSC.
        unsafe { _rdtsc() }
    }
}
#[cfg(not(target_arch = "x86_64"))]
mod cpu {
    pub(crate) fn has_rdseed() -> bool {
        false
    }
    pub(crate) fn rdseed(_: &mut u64) -> bool {
        false
    }
    pub(crate) fn ticks() -> u64 {
        static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64
    }
}
pub(crate) use cpu::{has_rdseed, rdseed, ticks};
