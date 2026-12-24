//! The LWE component: the Fujisaki-Okamoto transform around `encryption`. Its key is given in `KEY` bytes, of which the first kb count.
use super::encryption::{self, Recipient};
use super::keccak::{tree, x, RATE};
use super::{differ, How, HEAD, KEY, MESSAGE, SALT, SEED};
use crate::sys::{narrow, Buf};
use crate::Error;
use core::ops::Range;

/// The public key pk2, its key hash, and its `name`, the hash X(28, ids | pk2) that the combination uses.
pub(crate) struct Public {
    pub bytes: Vec<u8>,
    pub hash: [u8; 64],
    pub name: [u8; 64],
}
/// A secret key. It does not hold the y_i, which decapsulation does not use.
pub(crate) struct Secret {
    /// The matrix seed, the key hash, the name, zeta, and a checksum of these and the secret vectors.
    pub short: Buf<u8>,
    pub vectors: Buf<i16>,
}
const HASH: Range<usize> = SEED..SEED + 64;
const NAME: Range<usize> = HASH.end..HASH.end + 64;
const ZETA: Range<usize> = NAME.end..NAME.end + 40;
const SUM: Range<usize> = ZETA.end..ZETA.end + 8;

/// Writes the core ciphertext and gives the pre-key.
fn encrypt(h: How, seed: &[u8], to: Recipient, salt: &[u8], message: &[u8], core: &mut [u8]) -> Result<[u8; 40], Error> {
    let mut stream = x(h.cpu, 49, &[&[h.p.pid], seed, salt, message]);
    let pre_key = stream.take();
    core[..SALT].copy_from_slice(salt);
    stream.read(&mut core[SALT..HEAD]);
    encryption::body(h, seed, to, message, &mut |out| stream.read(out), &mut core[HEAD..])?;
    Ok(pre_key)
}
fn derive(h: How, pkh: &[u8], w: &[u8; 40], core: &[u8]) -> [u8; KEY] {
    let digest: [u8; 56] = tree(h.cpu, 56, h.p.pid, pkh, core).take();
    x(h.cpu, 52, &[&[h.p.pid], w, &core[..32], &digest]).take()
}
fn relabel(pkh: &[u8], ct: &mut [u8]) {
    ct[HEAD - 64..].iter_mut().zip(pkh).for_each(|(c, h)| *c ^= *h)
}

impl Public {
    /// The length has been checked.
    #[inline(never)]
    pub(crate) fn new(h: How, bytes: Vec<u8>) -> Result<Public, Error> {
        assert!(bytes.len() == h.p.pk());
        if !encryption::check(h.p, &bytes[SEED..]) {
            return Err(Error::Malformed);
        }
        Ok(Public { hash: tree(h.cpu, 51, h.p.pid, &[], &bytes).take(), name: x(h.cpu, 28, &[&[h.p.id, h.p.pid], &bytes]).take(), bytes })
    }
    /// Encapsulates with the salt and the message at the start of `fresh`: writes ct2 and gives K2.
    #[inline(never)]
    pub(crate) fn seal(&self, h: How, fresh: &[u8; SALT + MESSAGE], ct: &mut [u8]) -> Result<[u8; KEY], Error> {
        let ((seed, y), (salt, message)) = (self.bytes.split_at(SEED), fresh.split_at(SALT));
        let pre_key = encrypt(h, seed, Recipient::Public(&encryption::unpack(y)), salt, &message[..h.p.message()], ct)?;
        let key = derive(h, &self.hash, &pre_key, ct);
        relabel(&self.hash, ct);
        Ok(key)
    }
}

impl Secret {
    /// The key pair of a seed, with the check of the public key.
    #[inline(never)]
    pub(crate) fn new(h: How, sigma2: &[u8; 48]) -> Result<(Secret, Public), Error> {
        let (mut stream, mut short, mut pk) = (x(h.cpu, 53, &[&[h.p.pid], sigma2]), h.kept(SUM.end)?, vec![0; h.p.pk()]);
        let mut coins = x(h.cpu, 48, &[&[h.p.pid], &stream.take::<80>()]);
        stream.read(&mut short[ZETA]);
        pk[..SEED].copy_from_slice(&coins.take::<RATE>()[..SEED]);
        let vectors = encryption::key(h, &mut |out| coins.read(out), &mut pk)?;
        let public = Public::new(h, pk)?;
        short[..NAME.end].copy_from_slice(&[&public.bytes[..SEED], &public.hash, &public.name].concat());
        let mut key = Secret { short, vectors };
        let sum = key.checksum();
        key.short[SUM].copy_from_slice(&sum);
        Ok((key, public))
    }
    pub(crate) fn name(&self) -> &[u8] {
        &self.short[NAME]
    }
    /// Against accidental damage only. Every step is one-to-one, so a change within one group of eight bytes always shows.
    fn checksum(&self) -> [u8; 8] {
        let parts = [narrow(&self.vectors), &self.short[..SUM.start]];
        let step = |sum: u64, group: &[u8; 8]| (sum ^ u64::from_le_bytes(*group)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
        parts.iter().flat_map(|part| part.as_chunks().0).fold(1, step).to_le_bytes()
    }
    /// Decapsulates: gives K2, and all ones if the ciphertext was rejected. Whether the key is damaged is public.
    #[inline(never)]
    pub(crate) fn open(&self, h: How, ct: &[u8]) -> Result<([u8; KEY], u8), Error> {
        if differ(&self.checksum(), &self.short[SUM]) != 0 {
            return Err(Error::Malformed);
        }
        let (mut core, mut again, message) = (ct.to_vec(), h.scratch::<u8>(h.p.ct())?, &mut [0; MESSAGE][..h.p.message()]);
        relabel(&self.short[HASH], &mut core);
        encryption::decode(h.p, &self.vectors, &core[HEAD..], message);
        let mut w = encrypt(h, &self.short[..SEED], Recipient::Own(&self.vectors), &core[..SALT], message, &mut again)?;
        let rejected = differ(&core, &again);
        w.iter_mut().zip(&self.short[ZETA]).for_each(|(w, zeta)| *w ^= rejected & (*w ^ zeta));
        Ok((derive(h, &self.short[HASH], &w, &core), rejected))
    }
    /// One ciphertext there and back, which compares the y_i with the secret vectors. The outcome is public.
    #[inline(never)]
    pub(crate) fn consistency_test(&self, h: How, pk: &Public) -> Result<(), Error> {
        let mut ct = vec![0; h.p.ct()];
        let key = pk.seal(h, &[0xb1; SALT + MESSAGE], &mut ct)?;
        if differ(&key, &self.open(h, &ct)?.0) != 0 {
            return Err(Error::Malformed);
        }
        Ok(())
    }
}
