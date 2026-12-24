use crate::Error;
use crate::bits::load_number;

/// A cryptographically secure source of random bytes, which the caller supplies.
///
/// Proofs need fresh coins. Two different proofs made from the same coins reveal the secret key.
pub trait CryptoRng {
    /// Fills `bytes` with uniformly random bytes.
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error>;
}

/// Draws random little-endian integers.
pub(crate) fn numbers<G: CryptoRng>(rng: &mut G, count: usize) -> Result<Vec<u128>, Error> {
    let mut bytes = vec![0; 16 * count];
    rng.fill(&mut bytes)?;
    let mut numbers = Vec::with_capacity(count);
    for i in 0..count {
        numbers.push(load_number(&bytes, 16 * i));
    }
    Ok(numbers)
}
