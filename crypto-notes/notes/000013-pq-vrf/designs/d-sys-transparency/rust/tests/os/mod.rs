//! The generator of the tests and the example.

use std::{fs::File, io::Read};

use super::{CryptoRng, Error};

/// The operating system's generator, read from `/dev/urandom`.
pub struct OsRng;

impl CryptoRng for OsRng {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        File::open("/dev/urandom")
            .and_then(|mut file| file.read_exact(bytes))
            .map_err(|error| Error::Randomness(error.kind()))
    }
}
