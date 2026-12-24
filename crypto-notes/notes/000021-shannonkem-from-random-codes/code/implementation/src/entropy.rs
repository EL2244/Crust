//! Randomness: the sources, and the hedging key that is mixed into it.
#![forbid(unsafe_code)]
use crate::sys::{self, scrubbed, Buf, Keep};
use crate::{Error, Memory};
use core::fmt;
use std::time::{SystemTime, UNIX_EPOCH};

/// Bytes in one draw.
pub const DRAW_BYTES: usize = 88;

/// A source of fresh randomness. Key generation and encapsulation take two draws each.
///
/// The first 40 bytes of a draw enter the coin as they are; the last 48 are hashed with the hedge.
pub trait Entropy {
    /// Fills `out` with new bytes, or fails.
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error>;
}

/// 32 bytes from the system (`getrandom` on Linux), 40 from the processor's RDSEED, and 16 from two clocks.
#[derive(Debug)]
pub struct SystemEntropy {
    rdseed: bool,
}
impl SystemEntropy {
    /// The source of the specification. Fails if the processor has no RDSEED.
    pub fn new() -> Result<Self, Error> {
        if sys::has_rdseed() {
            Ok(SystemEntropy { rdseed: true })
        } else {
            Err(Error::Entropy)
        }
    }
    /// Takes the 40 processor bytes from the system generator as well. Security then rests on that generator or
    /// on the hedge. A call needs 256, 320, 384 unpredictable bits at levels 1, 3, 5. The Linux generator gives 256, so
    /// above level 1 security rests on the hedge.
    pub fn without_rdseed() -> Self {
        SystemEntropy { rdseed: false }
    }
}
impl Entropy for SystemEntropy {
    fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
        if !sys::system_bytes(&mut out[..if self.rdseed { 32 } else { 72 }]) {
            return Err(Error::Entropy);
        }
        if self.rdseed {
            sys::scrubbed(|| processor_words(&mut out[32..72], sys::rdseed))?;
        }
        let now = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |t| t.as_nanos() as u64);
        out[72..80].copy_from_slice(&now.to_le_bytes());
        out[80..].copy_from_slice(&sys::ticks().to_le_bytes());
        Ok(())
    }
}

/// A word equal to the one before is drawn again; 2^22 bad reads in a row mean that the source is dead or stuck.
pub(crate) fn processor_words(out: &mut [u8], mut read: impl FnMut(&mut u64) -> bool) -> Result<(), Error> {
    let mut x = [0u64; 2];
    for (i, o) in out.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let mut bad = 0;
        while !read(&mut x[0]) || (i > 0 && x[0] == x[1]) {
            bad += 1;
            if bad == 1 << 22 {
                return Err(Error::Entropy);
            }
            core::hint::spin_loop();
        }
        (*o, x[1]) = (x[0].to_le_bytes(), x[0]);
    }
    Ok(())
}

/// The hedging key: a party's own long-term secret of 48 random bytes, mixed into every coin. Wiped on drop.
pub struct Hedge(pub(crate) Buf<u8>);
impl Hedge {
    /// Moves the bytes into protected memory and wipes `bytes`.
    pub fn new(bytes: &mut [u8; 48], memory: Memory) -> Result<Hedge, Error> {
        scrubbed(|| {
            let differ = bytes.iter().fold(sys::opaque_zero() as u8, |d, x| d | x ^ bytes[0]);
            let r = Buf::new(48, memory, Keep::AcrossFork).map(|mut b| {
                b.copy_from_slice(bytes);
                Hedge(b)
            });
            sys::wipe(bytes);
            if differ == 0 {
                Err(Error::Hedge)
            } else {
                r
            }
        })
    }
}
impl fmt::Debug for Hedge {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("Hedge(..)")
    }
}
