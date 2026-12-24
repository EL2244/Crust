//! KeyGen, Encaps and Decaps on byte strings. The R coordinate pairs (x_i, z_i) are in the order positions, B_1, B_2.
use crate::error::{need, Abort, Error};
use crate::field::{choose, same, zero};
use crate::matrix::{unit, Mat};
use crate::params::Params;
use crate::shake::{hash, pieces, stream};
use crate::steady::{self, mirror, turn};
use crate::wire::{read, size, split, three, write};
use std::io::Read;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// A shared key of 64 bytes, or a secret key. It is wiped on drop only under WipingAllocator.
pub struct Key(Vec<u8>);
impl Key {
    /// Its bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}
/// Returns the secret key. Its first public_len() bytes are the public key.
/// The hedge is hashed into the seed together with the system's randomness. A hedge of zeros gives the algorithm of the paper.
pub fn keygen(par: Params, hedge: &[u8; 32]) -> Result<Key, Error> {
    Ok(guard(|| par.keygen(hedge))?)
}
/// Returns the ciphertext and the shared key. After an error, do not retry with the same public key.
pub fn encaps(par: Params, hedge: &[u8; 32], public: &mut dyn Read) -> Result<(Vec<u8>, Key), Error> {
    Ok(guard(|| par.encaps(hedge, &whole(public, par.public_len())?))?)
}
/// Returns the shared key, or the implicit rejection key if a ciphertext of the correct length is rejected.
pub fn decaps(par: Params, secret: &mut dyn Read, text: &mut dyn Read) -> Result<Key, Error> {
    Ok(guard(|| par.decaps(&whole(secret, par.secret_len())?, &whole(text, par.text_len())?))?)
}

type Done<T> = Result<T, Abort>;
/// A panic becomes an error, except in test builds.
fn guard<T>(f: impl FnOnce() -> Done<T>) -> Done<T> {
    if cfg!(feature = "testing") {
        return f();
    }
    catch_unwind(AssertUnwindSafe(f)).unwrap_or(Err(Abort::Panic))
}
fn whole(x: &mut dyn Read, len: usize) -> Done<Vec<u8>> {
    let mut b = vec![0; len];
    x.read_exact(&mut b).map_err(|_| Abort::Short)?;
    need(x.read_exact(&mut [0]).is_err_and(|e| e.kind() == std::io::ErrorKind::UnexpectedEof), Abort::Long).map(|_| b)
}
fn take<'a>(x: &mut &'a [u8], n: usize) -> &'a [u8] {
    x.split_off(..n).unwrap()
}

/// Decoding of keys and ciphertexts.
impl Params {
    /// Rejection sampling keeps a two-byte integer if its quotient by p^3 is below this number, which is 1 for p = 37.
    fn kept(&self) -> u16 {
        (65536 / (self.f.p as u32).pow(3)) as u16
    }
    fn expand(&self, seed: &[u8]) -> Option<Mat> {
        let [_, w, _, k, r] = self.sizes();
        let l = r * (r + 1) / 2 - w * (w - 1) / 2;
        let x = hash(9, self.set, &[seed], &[], 2 * ((13 * l.div_ceil(3)).div_ceil(10) + self.slack));
        let x: Vec<u8> = { x }.chunks(2).map(|x| three(self.f, x)).filter(|x| x.1 < self.kept()).flat_map(|x| x.0).collect();
        let (mut x, mut u) = (x.get(..l)?, Mat::new(r + 1, r + 1));
        (0..k).for_each(|i| u[i][i + 1..r].copy_from_slice(take(&mut x, r - i - 1)));
        (0..r).for_each(|i| u[i][r] = x[i]);
        Some(mirror(self.f, u, r))
    }
    /// Decodes a public key into id', (C_1, t_1) and (C_0, t_0).
    pub(crate) fn public(&self, pk: &[u8]) -> Done<(Vec<u8>, [Mat; 2])> {
        let ([h, w, g, k, r], (on, x, valid)) = (self.sizes(), read(self.f, &pk[66..], self.objects()[0]));
        let ((p, n), mut u, mut x) = (split(&on, r), Mat::new(r + 1, r + 1), &x[..]);
        need(pk[..2] == [1, self.set] && valid != 0 && p.len() == h, Abort::Invalid)?;
        (0..h).for_each(|i| p[i + 1..].iter().zip(take(&mut x, h - i - 1)).for_each(|(j, a)| u[p[i]][*j] = *a));
        for &i in &p {
            let y = take(&mut x, g);
            need((0..w).take_while(|&j| n[j] < i).all(|j| y[w + j] == 0), Abort::Invalid)?;
            n.iter().zip(y).for_each(|(j, a)| u[i][*j] = *a)
        }
        p.iter().chain(&n).zip(x).for_each(|(i, a)| u[*i][r] = *a);
        (0..w).for_each(|j| u[n[j]][k + j] = self.f.p - 1);
        let both = [mirror(self.f, u, r), self.expand(&pk[2..66]).ok_or(Abort::Invalid)?];
        Ok((hash(7, self.set, &[], &[&pieces(8, self.set, &[], pk)], 64), both))
    }
    /// Decodes Delta (gram = 0) or Gamma (gram = 1): the bits, and rows (1, Sigma, s) followed by (0, s, 0). Branches only on validity.
    pub(crate) fn chart(&self, x: &[u8], gram: usize) -> Done<(Vec<u8>, Mat)> {
        let (g, (marks, mut x, mut valid)) = (2 * self.w, read(self.f, x, self.objects()[1 + 2 * gram]));
        let mut u = Mat::new(g + 1, g + 1);
        x.extend(vec![0; g]);
        let mut x = &x[..];
        for i in 0..g {
            u[i][i + 1 - gram..g].copy_from_slice(take(&mut x, g - i - 1 + gram));
            valid &= !marks[i] | same(&u[i], &u[g])
        }
        need(valid != 0, Abort::Invalid)?;
        (0..g).for_each(|i| u[i][g] = x[i]);
        let u = mirror(self.f, u, g - g * gram);
        Ok((marks, Mat::of(g + 1, 2 * g + 1, |i| [&unit(g, i), &u[i]].concat())))
    }
    /// Decodes the first object of a ciphertext: the bits, and the basis of V with tau, followed by the vector for tau-bar.
    pub(crate) fn body(&self, ct: &[u8]) -> Done<(Vec<u8>, Mat)> {
        let (g, (on, x, valid)) = (2 * self.w, read(self.f, ct, self.objects()[2]));
        let ((piv, free), mut v) = (split(&on, 2 * g + 1), Mat::new(g + 1, 2 * g + 1));
        need(valid != 0 && piv.len() == g, Abort::Invalid)?;
        x.chunks(g + 1).enumerate().for_each(|(i, x)| free.iter().zip(x).for_each(|(j, a)| v[i][*j] = *a));
        need((0..g).all(|i| v[i][..piv[i]].iter().all(|a| *a == 0)), Abort::Invalid)?;
        (0..g).for_each(|i| v[i][piv[i]] = 1);
        Ok((on, v))
    }
}

/// The algorithms.
impl Params {
    fn seed(&self, t: u8, hedge: &[u8]) -> Vec<u8> {
        let seed = hash(0, self.set, &[&[t], &self.fresh(), hedge], &[], 64);
        self.leak(&seed);
        seed
    }
    pub(crate) fn tau(&self, id: &[u8], key: &[u8]) -> Vec<u8> {
        hash(12, self.set, &[&id[..32], key], &[], 272)
    }
    fn digest(&self, id: &[u8], ct: &[u8]) -> Vec<u8> {
        hash(11, self.set, &[id], &[&pieces(16, self.set, &id[..32], ct)], 272)
    }
    pub(crate) fn pairs(&self, id: &[u8], mut s: [Mat; 2], key: &[u8]) -> Done<([Mat; 2], u8)> {
        let [h, _, _, k, r] = self.sizes();
        let tags = self.f.sum(1, &s[1][r][k..], self.f.p - 1, &read(self.f, key, (0, self.ka)).1);
        (k..).zip(tags).for_each(|(i, t)| (s[1][i][r], s[1][r][i]) = (t, t));
        steady::pairs(self, s, &stream(3, self.set, &id[..32], key, 184 * h)).ok_or(Abort::Stop)
    }
    fn keygen(self, hedge: &[u8]) -> Done<Key> {
        let (seed, mut key) = (self.seed(1, hedge), Vec::with_capacity(self.secret_len()));
        key.extend([1, self.set].iter().chain(&stream(1, self.set, &seed, &[0], 64)));
        self.open(&mut key[2..]);
        let coins = stream(1, self.set, &seed, &[1], 64 + self.h.div_ceil(4) + 92 * self.h);
        let own = hash(10, self.set, &[&seed], &[], steady::MIX * self.h);
        self.expand(&key[2..]).and_then(|t| steady::keygen(&self, t, &coins, &own, &mut key)).ok_or(Abort::Stop)?;
        Ok(Key(key))
    }
    fn encaps(self, hedge: &[u8], pk: &[u8]) -> Done<(Vec<u8>, Key)> {
        let ((id, s), mut symbols, mut count) = (self.public(pk)?, vec![0; self.ka], 0);
        let seed = self.seed(2, &hash(6, self.set, &[hedge, &id[..32]], &[], 32));
        for (x, over) in stream(1, self.set, &seed, &[1], 544).chunks(2).map(|x| three(self.f, x)) {
            let on = !zero((over as usize).wrapping_sub(self.kept() as usize) >> 63);
            (0..self.ka).for_each(|i| symbols[i] |= x[i % 3] & on & zero(i / 3 ^ count));
            count += on as usize & 1
        }
        // The second condition is a health test: K must have fewer than 72 zeros.
        need(3 * count >= self.ka && symbols.iter().map(|&x| zero(x as usize) & 1).sum::<u8>() < 72, Abort::Stop)?;
        let (mut key, mut ct) = (vec![], Vec::with_capacity(self.text_len()));
        write(self.f, &[], &symbols, &mut key);
        let (both, well) = self.pairs(self.open(&mut id.clone()), s, &key)?;
        need(well != 0, Abort::Stop)?;
        steady::publish(self.f, both, &mut ct).ok_or(Abort::Stop)?;
        ct.extend(self.tau(&id, &key));
        let key = hash(4, self.set, &[&id[..32], &key], &[&self.digest(&id, &ct)], 64);
        Ok((ct, Key(key)))
    }
    /// Never fails once the key is decoded. Rejects early on an invalid encoding and on the rare events listed in CONSTANT-TIME.md.
    fn decaps(self, sk: &[u8], ct: &[u8]) -> Done<Key> {
        let (f, g, (pk, z)) = (self.f, 2 * self.w, sk.split_at(self.public_len()));
        let ((id, s), (marks, mut ga)) = (self.public(pk)?, self.chart(&z[64..], 0)?);
        turn(f, &mut ga, &marks, [1, 1]);
        let back = steady::back(f, &ga).ok_or(Abort::Invalid)?;
        let verdict = guard(|| {
            let ((on, v), (marks, gram)) = (self.body(ct)?, self.chart(&ct[size(self.objects()[2])..], 1)?);
            let (mut plain, mut key, mut found) = (gram.clone(), vec![0; size((0, self.ka))], 0);
            turn(f, &mut plain, &marks, [f.p - 1, 1]);
            for (symbols, one) in steady::decrypt(&self, &{ ga }, &{ back }, &v, &{ plain }) {
                let mut x = vec![];
                write(f, &[], &symbols, &mut x);
                let first = one & same(&self.tau(&id, &x), &ct[ct.len() - 272..]) & !found;
                (key, found) = (choose(first, &x, &key), found | first);
                self.leak(&[one, found])
            }
            let [a, mut b] = self.pairs(&id, s, &key)?.0;
            turn(f, &mut b, &marks, [1, f.p - 1]);
            let [a, b] = [(a, v, on), (b, gram, vec![255; g])].map(|(x, y, on)| steady::equal(f, &x, &y, split(&on, 2 * g + 1)));
            Ok((key, found & a & b))
        });
        let ((key, mask), digest) = (verdict.unwrap_or_default(), self.digest(&id, ct));
        self.leak(&key);
        let [yes, no] = [(4, &key[..]), (5, &z[..64])].map(|(k, x)| hash(k, self.set, &[&id[..32], x], &[&digest], 64));
        Ok(Key(choose(mask, &yes, &no)))
    }
}
