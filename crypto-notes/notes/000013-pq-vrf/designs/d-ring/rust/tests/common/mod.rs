use ascon_ring_vrf::{RING_SIZE, Ring, SecretKey};

/// The same generator as in `tools/make_vectors.py`, with Knuth's MMIX constants.
pub fn test_bytes(seed: usize, len: usize) -> Vec<u8> {
    let mut state = seed as u64;
    let next = |_| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 56) as u8
    };
    (0..len).map(next).collect()
}

pub fn test_array<const N: usize>(seed: usize) -> [u8; N] {
    test_bytes(seed, N).try_into().unwrap()
}

/// A member of [`ring`], or an outsider if the index is too large.
pub fn key(index: usize) -> SecretKey {
    SecretKey::from_bytes(&test_array(index))
}

pub fn ring() -> Ring {
    let keys: Vec<_> = (0..RING_SIZE).map(|i| key(i).public_key()).collect();
    Ring::new(&keys).unwrap()
}
