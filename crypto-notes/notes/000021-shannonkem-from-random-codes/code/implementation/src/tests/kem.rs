//! The KEM.
use super::*;
use crate::keys::{how, set};
use crate::scheme::code::{Level, Mix, SLOT};
use crate::scheme::keccak::xof_by;
use crate::scheme::kem::{chain, checksum, coins, crowded, distances, mixes, overlap, sound, strip, How, Plan, KEPT, ROOT, SALT, TAG};
use crate::scheme::lanes::{Job, Lanes};
use crate::scheme::products::{half, pack, send, slack, syndromes, unpack};
use crate::scheme::sample::ranks;
use crate::scheme::tree::Tree;
use crate::sys::dispatch;
use code::{numbers, slots};
use core::sync::atomic::AtomicU8;

// 31 rows and the longest message; then the toy sets of second/parameters.txt
set!(
    Tw = Plan::new(
        0x97,
        704,
        [9, 9],
        [51, 124],
        [261, 5, 0],
        31,
        [3300, 9, 4],
        32,
        75,
        Level::new([8, 1, 66, 1, 2], &[&[4]]),
        Level::new([16, 29, 76, 2, 4], &[&[12, 9, 9, 3, 3, 3, 3], &[7, 4]])
    )
);
set!(
    Tk = Plan::new(
        0x98,
        704,
        [11, 9],
        [40, 25],
        [62, 1, 0],
        5,
        [1950, 6, 2],
        32,
        72,
        Level::new([8, 2, 64, 2, 4], &[&[17, 15, 13], &[18]]),
        Level::new([16, 3, 74, 1, 5], &[&[13, 12, 11, 10, 9], &[11, 10, 9], &[9]])
    )
);
set!(
    Tl = Plan::new(
        0x99,
        704,
        [9, 9],
        [58, 102],
        [249, 2, 0],
        17,
        [2100, 7, 3],
        32,
        140,
        Level::new([8, 2, 128, 3, 4], &[&[13, 12, 11], &[13]]),
        Level::new(
            [16, 15, 142, 1, 5],
            &[
                &[4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
                &[4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
                &[4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
            ]
        )
    )
);
set!(
    Tm = Plan::new(
        0x9a,
        704,
        [10, 11],
        [128, 30],
        [63, 16, 0],
        5,
        [3560, 9, 3],
        32,
        330,
        Level::new([8, 2, 310, 1, 8], &[&[16, 10, 9], &[12]]),
        Level::new([16, 3, 325, 0, 8], &[&[8, 8, 8, 8, 8], &[11, 10, 9], &[10]])
    )
);
set!(
    Tn = Plan::new(
        0x9b,
        1280,
        [16, 17],
        [100, 36],
        [40, 300, 0],
        6,
        [4900, 14, 3],
        32,
        255,
        Level::new([8, 2, 240, 1, 4], &[&[8, 6], &[7]]),
        Level::new([16, 3, 250, 1, 5], &[&[9, 8, 4], &[6]])
    )
);
set!(
    To = Plan::new(
        0x9c,
        1088,
        [12, 9],
        [64, 30],
        [61, 3, 0],
        6,
        [3150, 9, 2],
        48,
        130,
        Level::new([8, 2, 118, 1, 4], &[&[9, 7, 5], &[8]]),
        Level::new([16, 3, 128, 1, 6], &[&[12, 10, 8, 6, 4], &[11, 9, 5], &[8]])
    )
);
// fills all registers of scheme/gather.rs
set!(
    Tg = Plan::new(
        0x90,
        1152,
        [12, 12],
        [128, 30],
        [63, 4, 0],
        5,
        [1 << 20, 99, 99],
        32,
        330,
        Level::new([8, 2, 310, 1, 4], &[&[8, 6], &[7]]),
        Level::new([16, 3, 325, 1, 5], &[&[9, 8, 4], &[6]])
    )
);
// few words in scheme/gather.rs
set!(
    Th = Plan::new(
        0x70,
        1152,
        [12, 13],
        [74, 30],
        [63, 4, 0],
        5,
        [1 << 20, 99, 99],
        32,
        176,
        Level::new([8, 2, 161, 1, 4], &[&[8, 6], &[7]]),
        Level::new([16, 3, 173, 1, 5], &[&[9, 8, 4], &[6]])
    )
);
/// Runs a function for the three sets, and for any others that are named.
macro_rules! each_set {
    ($f:ident $args:tt $($r:ident)*) => {
        $f::<ShannonKem1> $args;
        $f::<ShannonKem3> $args;
        $f::<ShannonKem5> $args;
        $($f::<$r> $args;)*
    };
}

mod code;

fn stream(n: usize, d: u8, parts: &[&[u8]]) -> Vec<u8> {
    let mut o = vec![0; n];
    xof(&mut o, d, parts);
    o
}
struct Pair<R: KemSet>((SecretKey<R>, PublicKey<R>));
impl<R: KemSet> Pair<R> {
    fn public(&self) -> &PublicKey<R> {
        &self.0 .1
    }
}
impl<R: KemSet> core::ops::Deref for Pair<R> {
    type Target = SecretKey<R>;
    fn deref(&self) -> &SecretKey<R> {
        &self.0 .0
    }
}
fn key<R: KemSet>(i: u32, o: Options) -> Pair<R> {
    Pair(SecretKey::from_secret(&mut stream(R::SECRET_BYTES, 0, &[&[R::PLAN.id], &i.to_le_bytes(), &[0]]), o).unwrap())
}
fn fresh<R: KemSet>(i: u32) -> Vec<u8> {
    let mut f = stream(SALT + R::PLAN.mb, 0, &[&[R::PLAN.id], &i.to_le_bytes(), &[1]]);
    *f.last_mut().unwrap() &= R::PLAN.last;
    f
}
fn relabelled(ct: &[u8], pkh: &[u8; 64]) -> Vec<u8> {
    ct.iter().enumerate().map(|(i, c)| if (200..264).contains(&i) { c ^ pkh[i - 200] } else { *c }).collect()
}
fn tree(id: u8, prefix: &[u8], x: &[u8], b: Backend) -> [u8; 56] {
    let mut o = [0; 56];
    dispatch(b, Tree(&mut o, 24, id, prefix, x));
    o
}
/// Against values from Python's hashlib.
#[test]
fn trees() {
    let x = stream(4000, 96, &[]);
    for b in here() {
        let all: Vec<_> = (0..4000)
            .step_by(37)
            .chain([960, 961, 1024, 1025, 1088, 2048, 2112, 2113])
            .flat_map(|n| tree(7, &x[..n % 70], &x[..n], b))
            .collect();
        assert_eq!(hex(&stream(16, 13, &[&all])), "107f3057084507892ce59b1cd28dfd91");
    }
}
fn refusal<R: KemSet>(sk: &Pair<R>, ct: &[u8]) -> Vec<u8> {
    let pkh = sk.public().hash();
    stream(
        R::KEY_BYTES,
        20,
        &[R::PLAN.id(), &sk.kept[ROOT..KEPT], &ct[..SALT], &tree(R::PLAN.id, pkh, &relabelled(ct, pkh), Backend::Portable)],
    )
}
/// The line of vector i; it checks the round trip on the way.
fn line<R: KemSet>(i: u32, o: Options) -> (String, Pair<R>, Vec<u8>) {
    let sk = key::<R>(i, o);
    let (mut ct, k) = sk.public().seal(&fresh::<R>(i), o).unwrap();
    assert_eq!(sk.decapsulate(&ct, o).unwrap().expose(), k.expose());
    let (a, b) = (hex(&stream(16, 13, &[sk.public().as_bytes()])), hex(&stream(16, 13, &[&ct])));
    let t = hex(&stream(16, 13, &[&sk.table[..2 * R::PLAN.b.l << SLOT].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()]));
    *ct.last_mut().unwrap() ^= 1;
    let no = hex(sk.decapsulate(&ct, o).unwrap().expose());
    *ct.last_mut().unwrap() ^= 1;
    (format!("{} {i} try={} table={t} pk={a} ct={b} key={} refused={no}", hex(&[R::ID]), sk.tries, hex(k.expose())), sk, ct)
}
fn vectors<R: KemSet>(file: &str, o: Options) {
    let text = std::fs::read_to_string(format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let want: Vec<_> = text.lines().filter(|l| l.starts_with(&hex(&[R::ID]))).collect();
    assert!(!want.is_empty());
    want.iter().for_each(|w| assert_eq!(line::<R>(w.split(' ').nth(1).unwrap().parse().unwrap(), o).0, *w));
}

fn tamper<R: KemSet>(spots: usize, o: Options) {
    let (p, (_, sk, ct)) = (R::PLAN, line::<R>(0, o));
    let (z, table) = (SALT + TAG, p.ct - p.cells.div_ceil(8));
    let mut at = vec![0, SALT - 1, SALT, SALT + 79, SALT + 80, SALT + 95, SALT + 96, 199, 200, z - 1, z, table - 1, table, p.ct - 1];
    at.extend((0..spots).map(|i| i * p.ct / spots).chain((z + 9..table).step_by(p.a.k / 8 * 7 + 1024)));
    for (n, at) in at.into_iter().enumerate() {
        let mut c = ct.clone();
        c[at] ^= if at == p.ct - 1 { 128 } else { 1 << (n % 8) };
        assert_eq!(sk.decapsulate(&c, o).unwrap().expose()[..], refusal(&sk, &c), "byte {at}");
        assert!(sk.decapsulate_or_refuse(&c, o).unwrap().is_none(), "byte {at}");
    }
    // parts of two honest ciphertexts joined, fixed patterns, noise, and the core ciphertext
    let other = sk.public().seal(&fresh::<R>(9), o).unwrap().0;
    let mut odd: Vec<_> = [SALT, z, table].map(|cut| [&ct[..cut], &other[cut..]].concat()).into();
    odd.extend([vec![0; p.ct], vec![255; p.ct], stream(p.ct, 99, &[]), relabelled(&ct, sk.public().hash())]);
    odd.iter().for_each(|c| assert_eq!(sk.decapsulate(c, o).unwrap().expose()[..], refusal(&sk, c)));
    assert!(odd.iter().all(|c| sk.decapsulate_or_refuse(c, o).unwrap().is_none()));
    for n in [0, p.ct - 1, p.ct + 1] {
        assert_eq!(sk.decapsulate(&vec![0; n], o).unwrap_err(), Error::Length);
    }
}
#[test]
fn tampered_toys() {
    here().for_each(|b| {
        (
            tamper::<Tk>(40, options(b)),
            tamper::<Tl>(40, options(b)),
            tamper::<Tn>(20, options(b)),
            tamper::<Tg>(20, options(b)),
            tamper::<Th>(9, options(b)),
        )
            .0
    })
}
/// Every byte at and around those that are relabelled, and every bit of the last byte.
#[test]
fn tampered_label_and_fill() {
    let o = options(Backend::Avx512);
    let (_, sk, ct) = line::<Tl>(0, o);
    for (at, bit) in (192..272).map(|at| (at, at % 8)).chain((0..8).map(|bit| (ct.len() - 1, bit))) {
        let mut c = ct.clone();
        c[at] ^= 1 << bit;
        assert!(
            sk.decapsulate(&c, o).unwrap().expose() == refusal(&sk, &c) && sk.decapsulate_or_refuse(&c, o).unwrap().is_none(),
            "byte {at}"
        );
    }
}
/// The same bit in two bytes of the tag, of one row of z, and of the table.
#[test]
fn tampered_twice() {
    let (o, p) = (options(Backend::Avx512), <To as crate::keys::sealed::Sealed>::PLAN);
    let (_, sk, ct) = line::<To>(0, o);
    for (at, bit) in [150, SALT + TAG, p.ct - 40].into_iter().flat_map(|at| (0..8).map(move |bit| (at, bit))) {
        let mut c = ct.clone();
        (c[at] ^= 1 << bit, c[at + 9 + bit] ^= 1 << bit);
        assert!(sk.decapsulate_or_refuse(&c, o).unwrap().is_none(), "byte {at}");
    }
}
#[test]
fn tampered_level_1() {
    tamper::<ShannonKem1>(6, Options { threads: 2, ..options(Backend::Avx512) })
}
#[test]
fn tampered_at_full_size() {
    each_set!(tamper(0, Options { threads: 2, ..options(Backend::Avx512) }));
}
#[test]
fn interface() {
    (calls::<Tl>(), calls::<Tn>(), calls::<To>()).0
}
fn calls<R: KemSet>() {
    let (o, mut rng) = (options(Backend::Avx512), Draws { i: 1, n: 0 });
    let hedge = Hedge::new(&mut core::array::from_fn(|i| i as u8), o.memory).unwrap();
    let (sk, other) = (Pair(SecretKey::<R>::generate(&hedge, &mut rng, o).unwrap()), key::<R>(0, o));
    let copy = |k: &Pair<R>| PublicKey::<R>::from_bytes(k.public().as_bytes().to_vec()).unwrap();
    let mut secret = sk.expose().to_vec();
    let back = SecretKey::<R>::restore(&mut secret, o).unwrap();
    assert_eq!(secret, vec![0; R::SECRET_KEY_BYTES]);
    assert_eq!(SecretKey::<R>::restore(&mut secret, o).unwrap_err(), Error::Malformed);
    let mut long = vec![[sk.expose(), &[1]].concat(), sk.expose()[1..].to_vec(), vec![]];
    long.iter_mut().for_each(|x| assert_eq!(SecretKey::<R>::restore(x, o).unwrap_err(), Error::Length));
    assert!(long.concat().iter().all(|x| *x == 0));
    for at in [0, 47, 48, 79] {
        let mut torn = sk.expose().to_vec();
        torn[at] ^= 1;
        assert_eq!(SecretKey::<R>::restore(&mut torn, o).unwrap_err(), Error::Malformed);
    }
    assert_eq!((sk.trial(sk.public(), o), sk.trial(other.public(), o)), (Ok(()), Err(Error::Malformed)));
    assert_eq!(SecretKey::<R>::restore_pair(&mut sk.expose().to_vec(), o).unwrap().1.as_bytes(), sk.public().as_bytes());
    for _ in 0..20 {
        let (ct, k) = copy(&sk).encapsulate(&hedge, &mut rng, o).unwrap();
        assert_eq!(back.decapsulate(&ct, o).unwrap().expose(), k.expose());
        assert_eq!(other.decapsulate(&ct, o).unwrap().expose()[..], refusal(&other, &ct));
        assert_eq!(back.decapsulate_or_refuse(&ct, o).unwrap().unwrap().expose(), k.expose());
        assert!(
            other.decapsulate_or_refuse(&ct, o).unwrap().is_none()
                && k.expose().len() == R::KEY_BYTES
                && format!("{k:?}") == "SharedKey(..)"
        );
    }
    assert_eq!(back.decapsulate_or_refuse(&[0; 300], o).unwrap_err(), Error::Length);
    assert_eq!(rng.n, 42);
    // a sender who holds a changed public key is refused; if only y is changed, the text can be relabelled for the owner, who gets another key
    for at in [0, 40, 1000] {
        let mut changed = sk.public().as_bytes().to_vec();
        changed[at] ^= 1;
        let (near, mut taken) = (PublicKey::<R>::from_bytes(changed).unwrap(), 0);
        for _ in 0..8 {
            let (ct, k) = near.encapsulate(&hedge, &mut rng, o).unwrap();
            assert_eq!(back.decapsulate(&ct, o).unwrap().expose(), refusal(&sk, &ct));
            let moved = back.decapsulate_or_refuse(&relabelled(&relabelled(&ct, near.hash()), sk.public().hash()), o).unwrap();
            taken += moved.inspect(|x| assert_ne!(x.expose(), k.expose())).iter().count();
        }
        assert_eq!(taken > 0, at > 0);
    }
    let mut bad = sk.public().as_bytes().to_vec();
    bad[40 + 176..40 + 448].fill(0);
    assert_eq!(PublicKey::<R>::from_bytes(bad).unwrap_err(), Error::Malformed);
    assert_eq!(PublicKey::<R>::from_bytes(vec![0; 5]).unwrap_err(), Error::Length);
}

/// One changed bit in the table, the sums or the words, or a column set to zero, stops decapsulation.
#[test]
fn damaged_table() {
    struct Sound<'a>(&'a SecretKey<Tn>);
    impl Job for Sound<'_> {
        type Out = bool;
        fn run<S: Lanes>(self, s: S) -> bool {
            sound(s, crate::scheme::kem::mark(&self.0.kept[..KEPT + 64], &self.0.seed), &self.0.words, &self.0.table, &self.0.sums).is_ok()
        }
    }
    for o in here().map(options) {
        let (_, Pair((mut sk, _)), ct) = line::<Tn>(0, o);
        for (at, bit) in (0..sk.table.len()).step_by(4099).chain([sk.table.len() - 1]).zip((0..64).cycle()) {
            sk.table[at] ^= 1 << bit;
            assert_eq!(sk.decapsulate(&ct, o).unwrap_err(), Error::Malformed);
            sk.table[at] ^= 1 << bit;
        }
        for at in 0..sk.sums.len() {
            sk.sums[at] ^= 1 << (at % 64);
            assert_eq!(sk.decapsulate(&ct, o).unwrap_err(), Error::Malformed);
            sk.sums[at] ^= 1 << (at % 64);
        }
        for at in (0..sk.words.len()).rev().step_by(37).chain([0]) {
            sk.words[at] ^= 1 << (at % 64);
            assert_eq!(sk.decapsulate(&ct, o).unwrap_err(), Error::Malformed);
            sk.words[at] ^= 1 << (at % 64);
        }
        for (n, at, x) in [1, 2, 8, 16, 512]
            .into_iter()
            .flat_map(|n| (0..40).flat_map(move |i| [0, !0, !0 / 255 * 0x5a].map(|x| (n, 136 * i + i % 2 * 3, x))))
        {
            let was = sk.words[at..at + n].to_vec();
            sk.words[at..at + n].fill(x);
            assert_eq!(dispatch(o.backend, Sound(&sk)), was == vec![x; n]);
            sk.words[at..at + n].copy_from_slice(&was);
            (sk.words[at], sk.words[at + n + 7]) = (!sk.words[at], !sk.words[at + n + 7]);
            assert!(!dispatch(o.backend, Sound(&sk)));
            (sk.words[at], sk.words[at + n + 7]) = (!sk.words[at], !sk.words[at + n + 7]);
        }
        for at in (0..KEPT + 64 + 40).step_by(7).chain([KEPT + 63, KEPT + 103]) {
            let mut flip =
                || (*sk.kept[..KEPT + 64].iter_mut().chain(&mut sk.seed).nth(at).unwrap() ^= 1 << (at % 8), sk.decapsulate(&ct, o).err()).1;
            assert_eq!((flip(), flip()), (Some(Error::Malformed), None));
        }
        // one bit in each of two neighbouring words
        let all = [&sk.kept[..KEPT + 64], &sk.seed].concat();
        let mark = |x: &[u8]| crate::scheme::kem::mark(&x[..KEPT + 64], &x[KEPT + 64..]);
        for (a, b) in (0..8 * all.len() - 64).flat_map(|a| (0..64).map(move |b| (a, a / 64 * 64 + 64 + b))) {
            let mut x = all.clone();
            (x[a / 8] ^= 1 << (a % 8), x[b / 8] ^= 1 << (b % 8));
            assert!(mark(&x) != mark(&all));
        }
        let odd = 0x9e37_79b9_7f4a_7c15u64;
        let step = |x: u64| (x ^ x >> 32).wrapping_mul(odd).rotate_left(29);
        assert_eq!(mark(&all), all.as_chunks().0.iter().fold(odd, |o, x| step(o ^ u64::from_le_bytes(*x))));
        // two bits in one lane
        for (a, b) in (0..4096).map(|n| (1 << (n / 64), 1 << (n % 64))) {
            let mut flip = || (sk.words[99] ^= a, sk.words[107] ^= b, dispatch(o.backend, Sound(&sk))).2;
            assert!(!flip() && flip());
        }
        here().for_each(|b| assert!(dispatch(b, Sound(&sk))));
        // in a try that passes, in one that then fails, and in the state after one that fails anyway
        let [soon, late] = [false, true].map(|x| {
            (0..).flat_map(|i| SecretKey::<Tn>::from_secret(&mut stream(48, 96, &[&[i]]), o)).find(|k| (k.0.tries > 0) == x).unwrap().0
        });
        let faults: [(_, fn(&mut [u8], &mut [u64; 25])); 5] = [
            (&soon, |x, _| x[8] ^= 1),
            (&soon, |x, _| x.fill(0)),
            (&late, |_, s| s[24] ^= 1),
            (&late, |_, s| s[0] ^= 1),
            (&late, |_, s| s[9] ^= 1 << 40),
        ];
        for (sk, f) in faults {
            FAULT.set(Some(f));
            assert_eq!(SecretKey::<Tn>::from_secret(&mut sk.expose()[..48].to_vec(), o).unwrap_err(), Error::Malformed);
            // before the trial already
            FAULT.set(Some(f));
            assert_eq!(SecretKey::<Tn>::pair(&mut sk.expose()[..48].to_vec(), o).unwrap_err(), Error::Malformed);
        }
        assert!(sk.decapsulate(&ct, o).is_ok());
        sk.table[5 << 9..6 << 9].fill(0);
        assert_eq!(sk.decapsulate(&ct, o).unwrap_err(), Error::Malformed);
    }
}

/// The noise in each cell, from the words alone: the parity of u.w + x.v.
struct Noise<'a>(How<'a>, &'a [u64], &'a [u8], Vec<Vec<u8>>);
impl Job for Noise<'_> {
    type Out = Vec<Vec<u8>>;
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let Noise(h @ How { p, .. }, a, seed, fresh) = self;
        let one = |f: &Vec<u8>| {
            let b = Drawn::new(s, p.b.k, p.b.t, &coins(s, h, seed, &f[..SALT], &f[SALT..]).unwrap()[40 + TAG..]);
            let cell = |c: usize| {
                b.places(c / p.a.l)
                    .iter()
                    .map(|&x| x as usize)
                    .fold(0, |e, x| e ^ a[(2 * (c % p.a.l) + 1 - x / p.a.k) * a.len() / p.a.l / 2 + x % p.a.k / 64] >> (x % 64))
            };
            (0..p.cells).map(|c| cell(c) as u8 & 1).collect()
        };
        fresh.iter().map(one).collect()
    }
}
fn mix(p: &Plan, tag: &[u8]) -> Vec<Mix> {
    let mut x = vec![[0; 3]; p.code.rows];
    mixes(p, tag, &mut x);
    x
}
/// The distances from the cells of a ciphertext, or from given cells under a tag.
struct Seen<'a>(How<'a>, &'a [u64], &'a [u8], Result<&'a [u64], &'a [u8]>);
impl Job for Seen<'_> {
    type Out = Vec<u8>;
    fn run<S: Lanes>(self, s: S) -> Vec<u8> {
        let Seen(h, table, ct, from) = self;
        let mut y = vec![[0; 2]; h.p.b.l];
        match from {
            Ok(x) => strip(s, h, x, ct, &mut y).unwrap(),
            Err(x) => x.iter().enumerate().for_each(|(c, x)| y[c / h.p.a.l][c % h.p.a.l / 64] |= (*x as u64) << (c % h.p.a.l % 64)),
        }
        distances(s, h, table, &ct[SALT..], &y).unwrap().to_vec()
    }
}
/// The distances of the slots that were sent are the weights of the noise computed from the words alone, at the expected rate.
fn noise<R: KemSet>() {
    let (o, p) = (Options { threads: 2, ..options(Backend::Avx512) }, &R::PLAN);
    let sk = key::<R>(0, o);
    let e = dispatch(o.backend, Noise(how(p, o), &sk.words, &sk.seed, (0..20).map(fresh::<R>).collect()));
    let ct = sk.public().seal(&fresh::<R>(0), o).unwrap().0;
    let (d, x) = (
        dispatch(o.backend, Seen(how(p, o), &sk.table, &ct, Ok(&sk.words))),
        numbers(&p.code, &fresh::<R>(0)[SALT..], &mix(p, &ct[SALT..])),
    );
    let sent = x.iter().flat_map(|&x| slots(&p.code, x)).enumerate().map(|(j, a)| d[j << SLOT | a]);
    assert!(sent.eq(e[0].chunks(p.a.l).map(|e| e.iter().sum())));
    let rate = e.concat().iter().map(|x| *x as f64).sum::<f64>() / (20 * p.cells) as f64;
    assert!((rate - (1. - (-((p.a.t * p.b.t) as f64) / p.a.k as f64).exp()) / 2.).abs() < 0.01, "{rate}");
}
#[test]
fn noise_rate() {
    (noise::<Tl>(), noise::<ShannonKem1>()).0
}

struct Free<'a>(usize, usize, &'a [u8]);
impl Job for Free<'_> {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let Free(k, t, raw) = self;
        let w = Drawn::new(s, k, t, raw);
        for (i, raw) in raw.as_chunks::<8>().0.chunks(t).enumerate() {
            let mut free: Vec<u32> = (0..2 * k as u32).collect();
            let want: Vec<_> = raw.iter().map(|x| free.remove((u64::from_le_bytes(*x) % free.len() as u64) as usize)).collect();
            assert_eq!(w.places(i), want);
            assert!(want.iter().all(|&p| w.has(i, p)));
            assert_eq!(w.all(i).iter().map(|x| x.count_ones()).sum::<u32>(), t as u32);
        }
    }
}
/// Against the plain rule, on random numbers, on the least and greatest ranks, and on places that lie close together.
#[test]
fn sampler() {
    for (b, (k, t)) in
        here().flat_map(|b| [(64, 127), (64, 5), (64, 1), (2048, 33), (8256, 256), (8192, 1023), (241152, 469)].map(|x| (b, x)))
    {
        let mut raw = stream(8 * t * 18, 96, &[]);
        for near in [0, 1, !0] {
            for from in [0, u64::MAX / 2, u64::MAX] {
                raw.extend((0..t).map(|j| (2 * k - j) as u64).flat_map(|d| (from / d * d).wrapping_add(near).to_le_bytes()));
            }
        }
        for (step, from) in [1, 7, 31, 32, 33, 64, 500].into_iter().flat_map(|x| [0, 8000, k].map(|y| (x, y))) {
            raw.extend((0..t).flat_map(|j| ((from + step * (t - j)) as u64).to_le_bytes()));
            raw.extend(
                stream(4 * t, 97, &[])
                    .as_chunks()
                    .0
                    .iter()
                    .flat_map(|x| ((from + u32::from_le_bytes(*x) as usize % (step * t)) as u64).to_le_bytes()),
            );
        }
        dispatch(b, Free(k, t, &raw));
    }
}

use crate::scheme::products::{dots, Rows};
struct Dots(usize, usize, usize);
impl Job for Dots {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let Dots(kb, l, n) = self;
        let (mut a, b, mut cells, wide) = (stream(l * (kb + 72), 98, &[]), stream(n * kb + 3, 99, &[]), vec![[!0; 2]; n], kb + 72);
        a.chunks_mut(wide).for_each(|a| a[kb..kb.next_multiple_of(64)].fill(0));
        let [x, y] = [Rows { bytes: &a, pitch: wide }, Rows { bytes: &b[3..], pitch: kb }];
        let (mut turned, mut table) = (vec![[0; 2]; l], vec![0; (l * n).div_ceil(8)]);
        dots(s, Memory::BestEffort, [1, 2, 3, 64][l % 4], kb, l, x, y, &mut cells).unwrap();
        dots(s, Memory::BestEffort, 1, kb, n, y, x, &mut turned).unwrap();
        pack(l, &cells, &mut table);
        for c in 0..8 * table.len() {
            let want =
                c < l * n && a[c % l * wide..][..kb].iter().zip(&b[3 + c / l * kb..]).fold(1, |o, (a, b)| o ^ a & b).count_ones() % 2 == 1;
            assert!(
                table[c / 8] >> (c % 8) & 1 == want as u8 && (c >= l * n || turned[c % l][c / l / 64] >> (c / l % 64) & 1 != want as u64),
                "{kb} {l} {n} {c}"
            );
        }
        let mut back = vec![[7; 2]; n];
        unpack(l, &table, &mut back);
        assert!(back.iter().zip(&cells).all(|(x, y)| ((x[0] ^ y[0]) as u128 | ((x[1] ^ y[1]) as u128) << 64) << (128 - l) == 0));
    }
}
#[test]
fn dot_products() {
    for (b, kb) in here().flat_map(|b| (8..136).chain(960..1160).chain([4096, 6152]).step_by(8).map(move |x| (b, x))) {
        (1..14)
            .chain([16, 17, 25, 63, 100, 128])
            .for_each(|l| dispatch(b, Dots(kb, l, [1, 2, 3, 4, 5, 7, 8, 9, 17, 33, 128][(l + kb / 8) % 11])));
    }
}

/// The ranks by long multiplication on bytes.
fn plain_ranks(k: usize, raw: &[u8]) -> Vec<u64> {
    let (t, mut x) = (raw.len() / 8, vec![]);
    let rank = |j: usize| {
        if j % 8 == 0 && j + 8 <= t {
            x = raw[8 * j..if j + 16 <= t { 8 * j + 64 } else { 8 * t }].to_vec();
        }
        x.iter_mut().fold(0, |carry, x| {
            let y = *x as u64 * (2 * k - j) as u64 + carry;
            *x = y as u8;
            y >> 8
        })
    };
    (0..t).map(rank).collect()
}
fn fast_ranks(k: usize, t: usize, raw: &[u8]) -> Vec<u64> {
    let mut x = [raw, &[7]].concat();
    ranks(k, t, &mut x);
    assert_eq!(x.pop(), Some(7));
    x.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect()
}
/// Against the plain rule for every length of the last group, on random bytes and on runs of equal bytes; four known ranks.
#[test]
fn sender_ranks() {
    for (k, t) in (8..40).map(|t| (64, t)).chain([(80384, 264), (147072, 357), (233472, 463), (76736, 258), (524224, 511)]) {
        let mut raw = stream(8 * t * 20, 91, &[]);
        for (n, x) in raw.chunks_mut(8 * t).enumerate().skip(4) {
            x.iter_mut().enumerate().filter(|(i, _)| n < 8 || i % 64 % (3 * n) > 0).for_each(|(_, x)| *x = [0, 255, 0x55, 0xaa][n % 4]);
        }
        let want: Vec<_> = raw.chunks(8 * t).flat_map(|x| plain_ranks(k, x)).collect();
        assert!(want.iter().enumerate().all(|(j, &r)| r < (2 * k - j % t) as u64));
        assert_eq!(fast_ranks(k, t, &raw), want);
    }
    let r = fast_ranks(80384, 264, &(0..8 * 264).map(|i| i as u8).collect::<Vec<_>>());
    assert_eq!([r[0], r[1], r[8], r[9]], [39716, 109408, 80062, 50162]);
}
struct Places<'a>(usize, &'a [u64]);
impl Job for Places<'_> {
    type Out = Vec<u8>;
    fn run<S: Lanes>(self, s: S) -> Vec<u8> {
        let w = Drawn::new(s, self.0, self.1.len(), &self.1.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
        w.places(0).iter().flat_map(|x| x.to_le_bytes()).collect()
    }
}
#[test]
fn sample_lines() {
    fn one<R: KemSet>() {
        for l in more("sample", R::ID) {
            let (k, [t, i], x) = (R::PLAN.b.k, [0, 2].map(|n| l[n].parse::<usize>().unwrap()), unhex(&l[3]));
            let mut raw = stream(8 * t, 0, &[&[R::ID, 3]]);
            raw[64 * i..][..x.len()].copy_from_slice(&x);
            let r = fast_ranks(k, t, &raw);
            assert_eq!(format!("{:?}", &r[8 * i..][..x.len() / 8]).replace(['[', ']', ' '], ""), l[4], "{l:?}");
            here().for_each(|b| assert_eq!(hex(&stream(16, 13, &[&dispatch(b, Places(k, &r))])), l[5]));
        }
    }
    assert!(["zero", "ones", "count", "carry", "at", "under", "tight"]
        .iter()
        .all(|c| more("sample", Tk::ID).iter().any(|l| l[0] == "23" && l[1] == *c)));
    each_set!(one() Tk Tl Tm Tn To);
}
/// The chain as written: the first link and share, the last link, and the sum.
fn links(p: &Plan, seed: &[u8], fresh: &[u8]) -> [Vec<u8>; 4] {
    let all: Vec<_> = (0..p.links)
        .scan(vec![0; 52], |x, j| Some((*x = stream(52, 30, &[p.id(), seed, fresh, &[j as u8, (j >> 8) as u8], &x[..26]]), x.clone()).1))
        .collect();
    [
        all[0][..26].into(),
        all[0][26..].into(),
        all[all.len() - 1][..26].into(),
        (26..52).map(|i| all.iter().fold(0, |o, x| o ^ x[i])).collect(),
    ]
}
struct Chain<'a>(Plan, &'a [u8], &'a [u8]);
impl Job for Chain<'_> {
    type Out = Vec<u8>;
    fn run<S: Lanes>(self, s: S) -> Vec<u8> {
        crate::sys::bytes(&chain(s, how(&self.0, options(Backend::Portable)), [self.1, &self.2[..SALT], &self.2[SALT..]]).unwrap())[2..28]
            .into()
    }
}
/// Against the plain rule for every length of the message and at the ends of the counter, and the vectors.
#[test]
fn chains() {
    use crate::keys::sealed::Sealed;
    let x = stream(105, 87, &[]);
    for (mb, n) in (1..34).map(|mb| (mb, 3)).chain([1, 2, 255, 256, 257, 65536].map(|n| (33, n))) {
        let p = Plan { links: n, ..Tw::PLAN };
        here().for_each(|b| assert_eq!(dispatch(b, Chain(p, &x[..40], &x[40..72 + mb])), links(&p, &x[..40], &x[40..72 + mb])[3]));
    }
    fn one<R: KemSet>() {
        let (want, seed) = (more("chain", R::ID).remove(0), seed::<R>());
        assert_eq!(links(&R::PLAN, &seed, &fresh::<R>(0)).map(|x| hex(&x))[..], want);
        here().for_each(|b| assert_eq!(hex(&dispatch(b, Chain(R::PLAN, &seed, &fresh::<R>(0)))), want[3]));
    }
    each_set!(one() Tk Tl Tm Tn To);
}
/// The fill bits are the upper bits of the byte after the vectors, and every bit of the last byte takes both values.
#[test]
fn fill_bits() {
    fn one<R: KemSet>(nf: u32) {
        let (o, p, mut seen) = (options(Backend::Avx512), R::PLAN, [0, 0]);
        let mut pk = stream(p.pk, 90, &[]);
        pk[40..].fill(0x55);
        let pk = PublicKey::<R>::from_bytes(pk).unwrap();
        for f in (0..24).map(fresh::<R>) {
            let (last, x) = (
                pk.seal(&f, o).unwrap().0[p.ct - 1],
                stream(273 + 8 * p.b.l * p.b.t, 17, &[p.id(), &pk.as_bytes()[..40], &f, &links(&p, &pk.as_bytes()[..40], &f)[3]]),
            );
            assert_eq!((last ^ x[x.len() - 1]) as u32 >> (8 - nf), 0);
            seen = [seen[0] | last, seen[1] | !last];
        }
        assert_eq!((seen, p.fill.count_ones()), ([255; 2], nf));
    }
    (one::<Tk>(0), one::<Tl>(4), one::<Tw>(4), one::<ShannonKem1>(0)).0
}

/// The multipliers at their edges.
#[test]
fn remainders() {
    use crate::keys::sealed::Sealed;
    for p in [Tk::PLAN, Tn::PLAN, ShannonKem5::PLAN] {
        for l in [p.code.upper, p.code.lower] {
            let q = (1 << l.h) - 1;
            let near = |x: u32| (0..600).map(move |d| x.wrapping_add(d).wrapping_sub(300));
            (0..32)
                .flat_map(|b| near(1 << b).chain(near((!0 >> b) / q * q)))
                .chain((0..!0).step_by(9973))
                .for_each(|g| assert_eq!(l.multiplier(g), 1 + g % q));
        }
    }
}
thread_local!(/** Turns wiping off; then the depth of the stack is checked. */ static BARE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
/// Not inlined: the offset of BARE would be left on the stack.
#[inline(never)]
pub(crate) fn bare() -> bool {
    BARE.get()
}
pub(crate) fn wiping<R>(off: bool, f: impl FnOnce() -> R) -> R {
    BARE.set(off);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    BARE.set(false);
    r.unwrap_or_else(|e| std::panic::resume_unwind(e))
}
thread_local!(/** Damages the next draw of a key. */ pub(crate) static FAULT: std::cell::Cell<Option<fn(&mut [u8], &mut [u64; 25])>> = const { std::cell::Cell::new(None) });
const DEEP: usize = 4 * crate::sys::SCRUB / 8;
#[inline(never)]
fn paint() -> usize {
    core::hint::black_box(&mut [0xa5a5_a5a5_a5a5_a5a5u64; DEEP]).as_ptr() as usize
}
/// Pointers, lengths and heads have two zero bytes or more; random words almost never do.
#[allow(unsafe_code)]
fn left<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let (bare, low) = (bare(), paint());
    let (r, mut n) = (f(), 0);
    for i in 0..DEEP {
        let x = unsafe { (low as *const u64).add(i).read_volatile() };
        let plain = x.to_le_bytes().iter().filter(|&&b| b == 0 || b == 0xa5).count();
        if bare && x.to_le_bytes() != [0xa5; 8] {
            return (r, if DEEP - i < DEEP / 4 - 512 { 0 } else { 1 + 1024 * (DEEP - i) });
        }
        if plain < 2 || plain < 8 && i < DEEP - 128 && (DEEP - i).abs_diff(DEEP / 4) > 320 {
            n = n % 1024 + 1 + 1024 * (DEEP - i);
        }
    }
    (r, n)
}
/// Every helper thread of every test runs inside this check too.
#[track_caller]
pub(crate) fn clean<R>(f: impl FnOnce() -> R) -> R {
    let (r, n) = left(f);
    assert!(n == 0, "{} words left, the last at depth {}", n % 1024, n / 1024);
    r
}

fn steps<R: KemSet>(h: &Hedge, o: Options) {
    let mut r = Draws { i: 1, n: 0 };
    let (sk, pk) = (0..9).find_map(|_| clean(|| SecretKey::<R>::generate(h, &mut r, o).ok())).unwrap();
    if o.threads > 1 {
        let (mut secret, mut stored) = (sk.expose()[..48].to_vec(), sk.expose().to_vec());
        let _pairs = (
            clean(|| SecretKey::<R>::from_secret(&mut secret, o).unwrap()),
            clean(|| SecretKey::<R>::restore_pair(&mut stored, o).unwrap()),
        );
    }
    let mut stored = sk.expose().to_vec();
    let sk = clean(|| SecretKey::<R>::restore(&mut stored, o).unwrap());
    let (mut ct, _key) = clean(|| pk.encapsulate(h, &mut r, o).unwrap());
    let _key = clean(|| sk.decapsulate(&ct, o).unwrap());
    let _key = clean(|| sk.decapsulate_or_refuse(&ct, o).unwrap().unwrap());
    ct[0] ^= 1;
    let _key = clean(|| sk.decapsulate(&ct, o).unwrap());
    assert!(clean(|| sk.decapsulate_or_refuse(&ct, o).unwrap()).is_none());
}
/// After each step the stack below the caller holds zeros, the paint laid before, and a few words of the outermost
/// frames, none of them secret.
#[test]
fn stack_is_wiped() {
    assert!(left(|| crate::scheme::keccak::keccak1(&mut [1; 25])).1 % 1024 > 8, "the control must be seen");
    let deep = |f: fn()| wiping(true, || left(|| crate::sys::scrubbed(f)).1 > 0);
    assert!(deep(|| _ = core::hint::black_box(&mut [0u8; 61 << 10])) && !deep(|| _ = core::hint::black_box(&mut [0u8; 58 << 10])));
    // threads start on a cleared stack
    let low = paint() as *const u64;
    #[allow(unsafe_code)]
    crate::sys::crew(2, || assert!((200..1000).all(|i| unsafe { low.add(DEEP - i).read_volatile() }.to_le_bytes() != [0xa5; 8])));
    let mut bytes = [0; 48];
    xof(&mut bytes, 97, &[]);
    let h = clean(|| Hedge::new(&mut bytes, Memory::BestEffort).unwrap());
    let all = || {
        here().map(options).for_each(|o| {
            (
                steps::<Tk>(&h, o),
                steps::<Tl>(&h, o),
                steps::<Tm>(&h, o),
                steps::<Tn>(&h, o),
                steps::<To>(&h, o),
                steps::<Tw>(&h, o),
                steps::<Tg>(&h, o),
            )
                .0
        });
        here().for_each(|b| {
            (
                steps::<ShannonKem1>(&h, options(b)),
                steps::<ShannonKem1>(&h, Options { threads: 3, ..options(b) }),
                steps::<To>(&h, Options { threads: 3, ..options(b) }),
            )
                .0
        });
        here().filter(|b| *b >= Backend::Avx2).for_each(|b| {
            (steps::<ShannonKem3>(&h, options(b)), steps::<ShannonKem5>(&h, Options { threads: 1 + bare() as usize, ..options(b) })).0
        });
    };
    (wiping(true, all), all());
}
/// The caller's source of randomness finds nothing on the stack below it.
#[test]
fn source_sees_no_secret() {
    struct Looks(usize, Draws);
    impl Entropy for Looks {
        #[allow(unsafe_code)]
        fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
            let word = |at: usize| unsafe { (at as *const [u8; 8]).read_volatile() };
            let left = (self.0..&raw const out as usize)
                .step_by(8)
                .filter(|at| word(*at).iter().filter(|&&b| b == 0 || b == 0xa5).count() < 2)
                .count();
            assert!(left == 0, "{left} words before draw {}", self.1.n);
            crate::sys::scrubbed(|| self.1.draw(out))
        }
    }
    let (o, h) = (options(Backend::Avx512), Hedge::new(&mut stream(48, 97, &[]).try_into().unwrap(), Memory::BestEffort).unwrap());
    let (sk, mut r) = (key::<Tn>(0, o), Looks(paint(), Draws { i: 1, n: 0 }));
    let _kem = (SecretKey::<Tn>::generate(&h, &mut r, o), sk.public().encapsulate(&h, &mut r, o));
    assert_eq!(r.1.n, 4);
}

/// The fields, after kind and id, of the lines of this kind in vectors/.
fn more(kind: &str, id: u8) -> Vec<Vec<String>> {
    let file = if ["decode", "tie"].contains(&kind) { "decoder" } else { "parts" };
    let text = std::fs::read_to_string(format!("{}/vectors/{file}.txt", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let head = format!("{kind} {id:x} ");
    let got: Vec<_> = text.lines().filter_map(|l| Some(l.strip_prefix(&head)?.split(' ').map(String::from).collect())).collect();
    assert!(!got.is_empty());
    got
}
fn unhex(x: &str) -> Vec<u8> {
    (0..x.len() / 2).map(|i| u8::from_str_radix(&x[2 * i..][..2], 16).unwrap()).collect()
}
fn flip_lines<R: KemSet>(o: Options) {
    let (sk, l) = (key::<R>(0, o), &more("coins", R::ID)[0]);
    let ct = sk.public().seal(&fresh::<R>(0), o).unwrap().0;
    let fill = 8 * ct.len() - R::PLAN.fill.count_ones() as usize..8 * ct.len();
    assert!(fill.chain([1599, 1600, 2111]).all(|b| more("flip", R::ID).iter().any(|l| l[1] == b.to_string())));
    for l in more("flip", R::ID) {
        let (mut c, b) = (ct.clone(), l[1].parse::<usize>().unwrap());
        c[b / 8] ^= 1 << (b % 8);
        assert_eq!(hex(sk.decapsulate(&c, o).unwrap().expose()), l[2], "{} {b}", l[0]);
    }
    let (ct0, [core, other, stored]) = (relabelled(&ct, sk.public().hash()), ["core", "other", "stored"].map(|x| more(x, R::ID).remove(0)));
    assert_eq!(vec![hex(&stream(16, 13, &[&ct0])), hex(sk.decapsulate(&ct0, o).unwrap().expose())], core);
    assert_eq!(
        hex(sk.decapsulate(&relabelled(&ct0, key::<R>(other[0].parse().unwrap(), o).public().hash()), o).unwrap().expose()),
        other[1]
    );
    assert_eq!(hex(SecretKey::<R>::restore(&mut unhex(&stored[0]), o).unwrap().expose()), hex(sk.expose()));
    assert_eq!(hex(sk.public().hash()), more("tree", R::ID)[0][0]);
    let (hedge, mut rng) = (Hedge::new(&mut core::array::from_fn(|i| i as u8), o.memory).unwrap(), Draws { i: 1, n: 0 });
    // a toy key can fail the weight check
    let shown = |x: Result<(SecretKey<R>, _), _>| x.map(|x| hex(x.0.expose()));
    assert_eq!(shown(SecretKey::generate(&hedge, &mut rng, o)), shown(SecretKey::from_secret(&mut unhex(&l[0]), o)));
    let ct = sk.public().encapsulate(&hedge, &mut rng, o).unwrap().0;
    assert_eq!((hex(&ct[..SALT]), hex(&stream(16, 13, &[&ct[SALT..SALT + TAG]]))), (l[1][..2 * SALT].into(), l[2].clone()));
}
/// The least and the largest weight that pass, their neighbours, and weights that pass if the square is cut to 32 bits.
fn weights<R: KemSet>() {
    let k = R::PLAN.a.k;
    let least = (0..k).find(|w| (k - 2 * w).pow(2) <= 512 * k).unwrap();
    for (w, ok) in [
        (least, true),
        (least - 1, false),
        (k - least, true),
        (k - least + 1, false),
        ((k / 2).saturating_sub(32768), false),
        (k.min(k / 2 + 32768), false),
    ] {
        let mut pk = vec![0x55; R::PUBLIC_KEY_BYTES];
        pk[R::PUBLIC_KEY_BYTES - k / 8..]
            .iter_mut()
            .enumerate()
            .for_each(|(i, b)| *b = (255u32 >> (8 - w.saturating_sub(8 * i).min(8))) as u8);
        assert_eq!(PublicKey::<R>::from_bytes(pk).is_ok(), ok, "weight {w}");
    }
}
#[test]
fn weight_check() {
    each_set!(weights());
}

/// The sum and the two further bounds against plain counts, these at and just under its count. Words 'a' and 'b' of the key are made
/// equal on their first places, so that every pair has its turn as the one that shares most.
struct Caps(Plan, usize, usize);
impl Job for Caps {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let (p, a, b) = (&self.0.a, self.1, self.2);
        let mut raw = stream(8 * p.l * p.t, 94, &[&[a as u8, b as u8]]);
        raw.copy_within(8 * p.t * a..8 * (p.t * a + p.t / 2), 8 * p.t * b);
        let w = Drawn::new(s, p.k, p.t, &raw);
        let mut held = vec![0; 2 * p.k];
        (0..p.l).flat_map(|i| w.places(i)).for_each(|&x| held[x as usize] += 1);
        let o = (0..p.l).map(|i| w.places(i).iter().filter(|&&x| held[x as usize] > 1).count()).max().unwrap();
        let both = |i, j| w.places(i).iter().filter(|&&x| w.has(j, x)).count();
        let c = (0..p.l).flat_map(|i| (0..i).map(move |j| both(i, j))).max().unwrap();
        let tight = [o as u32, c as u32];
        assert_eq!(overlap(s, p, &w).min(1 << 30), held.iter().map(|&n| 1 << if n > 5 { 30 } else { n }).sum::<u64>().min(1 << 30));
        assert_eq!(crowded(s, p, &w, tight, &mut [7; 2048]), 0);
        for j in 0..2 {
            let mut under = tight;
            under[j] = under[j].wrapping_sub(1);
            assert_eq!(crowded(s, p, &w, under, &mut [7; 2048]), !0);
        }
    }
}
#[test]
fn key_bounds() {
    use crate::keys::sealed::Sealed;
    for b in here() {
        (0..58 * 58).for_each(|n| dispatch(b, Caps(Tl::PLAN, n / 58, n % 58)));
        (0..116).for_each(|n| dispatch(b, Caps(Tm::PLAN, n, 115 - n)));
        let last = ShannonKem5::PLAN.a.l - 1;
        [(0, 0), (0, 1), (last, 0), (last - 1, last)].into_iter().for_each(|(x, y)| dispatch(b, Caps(ShannonKem5::PLAN, x, y)));
    }
}

/// The pooled sums against one row for each place. Word j has `high(j)` places from k on, or random places; the slack is `over` more than the list needs.
struct Pool(usize, usize, usize, fn(usize) -> Option<usize>, isize);
impl Job for Pool {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let Pool(k, t, l, high, over) = self;
        let (mut raw, m) = (stream(8 * l * t, 89, &[]), &Matrix::new(k, &[7; 40], &[9]));
        for (n, x) in raw.as_chunks_mut().0.iter_mut().enumerate() {
            let r = u64::from_le_bytes(*x) % (k - t) as u64;
            *x = high(n / t + 1).map_or(*x, |h| (r + if (n + t) * 101 % t < h { k as u64 } else { 0 }).to_le_bytes());
        }
        let (w, chunk, kb) = (Drawn::new(s, k, t, &raw), (3 * t / 64).max(1) * 8, k / 8);
        let entries = (0..l)
            .map(|j| w.places(j).iter().filter(|&&x| x >= k as u32).count())
            .map(|n| n + chunk.saturating_sub(n).next_multiple_of(2))
            .sum::<usize>();
        let slack = entries.saturating_sub(l * t / 2).saturating_add_signed(over);
        let (threads, z, mut cells, mut want) =
            (1 + (l + over as usize) / 2 % 3, std::sync::Mutex::new(vec![7; l * kb]), vec![[0; 2]; l], vec![0; l * k / 64]);
        let gave = std::sync::Mutex::new(0);
        let done = |at, len, x: &mut [[u64; 136]]| {
            z.lock().unwrap().chunks_mut(kb).zip(x).for_each(|(z, x)| z[at..at + len].copy_from_slice(&crate::sys::bytes(x)[..len]));
            *gave.lock().unwrap() |= 2 << (at / 256 % 7);
            2 << (at / 256 % 7)
        };
        let made = crate::sys::crew(threads, || {
            send(s, k, Memory::BestEffort, threads, m, &w.1, slack, l, half(w.bits(), l, 0), Some(half(w.bits(), l, 1)), &mut cells, done)
        })
        .unwrap();
        assert_eq!(
            made,
            (
                (if l * t / 2 + slack < entries { l * t } else { (l * t).min(l * t / 2 + slack) } + 1).next_multiple_of(8),
                *gave.lock().unwrap()
            )
        );
        let mut b = vec![[0; 8]; (k / 64 + 2).next_multiple_of(32)];
        for (j, (want, z)) in want.chunks_mut(k / 64).zip(z.into_inner().unwrap().chunks(kb)).enumerate() {
            for id in w.places(j).iter().filter_map(|x| (*x as u64).checked_sub(k as u64)).collect::<Vec<_>>().chunks(8) {
                s.run(|| m.strings(s, k / 64, s.ld64(&[id, &[0; 8]].concat(), 0), &mut b));
                want.iter_mut().zip(&b).for_each(|(o, b)| *o = b[..id.len()].iter().fold(*o, |o, x| o ^ x));
            }
            assert!(want.iter().zip(w.lo(j)).flat_map(|(a, b)| (a ^ b).to_le_bytes()).eq(z.iter().copied()), "{k} {t} {l} {over} {j}");
            let dot = |i| (0..k / 64).fold(0, |o, c| o ^ w.lo(i)[c] & w.hi(j)[c] ^ w.hi(i)[c] & want[c]).count_ones() as u64;
            assert!((0..l).all(|i| (cells[j][i / 64] >> (i % 64) ^ dot(i)) & 1 == 0));
        }
    }
}
#[test]
fn pooled_rows() {
    let kinds: [fn(usize) -> Option<usize>; 10] = [
        |_| Some(128),
        |j| Some(128 + 1 / j.max(1)),
        |j| Some(128 - 1 / j.max(1)),
        |j| Some(if j < 5 { 96 } else { 160 }),
        |_| None,
        |_| Some(0),
        |_| Some(999),
        |j| Some(j % 3 * 40),
        |j| Some(60 + j % 9),
        |j| Some(j * j % 7),
    ];
    for (b, (k, t, l)) in here().flat_map(|b| {
        [
            (704, 9, 21),
            (1088, 67, 128),
            (1344, 200, 1),
            (1408, 256, 21),
            (1024, 457, 30),
            (640, 220, 40),
            (8256, 71, 5),
            (16448, 17, 17),
            (66112, 10, 2),
        ]
        .map(|x| (b, x))
    }) {
        for (high, over) in kinds.iter().flat_map(|h| [-9, -1, 0, 1, 99999].map(|o| (*h, o))) {
            dispatch(b, Pool(k, t, l, high, over));
        }
    }
}
/// The chance of the public outcome of the pooled sums, from the sets.
#[test]
fn rare_outcomes() {
    use crate::keys::sealed::Sealed;
    for p in [ShannonKem1::PLAN, ShannonKem3::PLAN, ShannonKem5::PLAN] {
        let spare = 2. * (p.slack() as f64 - 1.).powi(2) / (p.b.t * p.b.l) as f64 / 2f64.ln() - (p.rare + 2) as f64;
        assert!((0.0..1.0).contains(&spare));
    }
    assert_eq!([ShannonKem1::PLAN.rare, ShannonKem3::PLAN.rare, ShannonKem5::PLAN.rare], [192, 256, 320]);
    assert_eq!([Tn::PLAN.slack(), slack(63, 434, 328)], [17 * 36, 1766]);
    assert!((1. + (-6f64).exp()).powi(128) < 1.4);
}
// so much noise that decoding fails
set!(
    Tx = Plan::new(
        b'y',
        704,
        [40, 40],
        [40, 21],
        [46, 2, 0],
        7,
        [1 << 20, 99, 99],
        32,
        48,
        Level::new([8, 2, 42, 2, 4], &[&[4]]),
        Level::new([16, 4, 49, 1, 5], &[&[4]])
    )
);
#[test]
fn trial_runs() {
    let o = options(Backend::Avx512);
    let hedge = Hedge::new(&mut core::array::from_fn(|i| i as u8), o.memory).unwrap();
    assert!(SecretKey::<Tx>::pair(&mut stream(48, 96, &[]), o).is_ok());
    assert_eq!(SecretKey::<Tx>::from_secret(&mut stream(48, 96, &[]), o).unwrap_err(), Error::Malformed);
    assert_eq!(SecretKey::<Tx>::generate(&hedge, &mut Draws { i: 1, n: 0 }, o).unwrap_err(), Error::Malformed);
}
// no key passes
set!(
    Ty = Plan::new(
        b'y',
        704,
        [9, 9],
        [40, 21],
        [46, 2, 0],
        7,
        [0, 99, 99],
        32,
        48,
        Level::new([8, 2, 42, 2, 4], &[&[4]]),
        Level::new([16, 4, 49, 1, 5], &[&[4]])
    )
);
/// 100 tries, each run twice.
#[test]
fn tries_end() {
    thread_local!(static SEEN: std::cell::Cell<u32> = const { std::cell::Cell::new(0) });
    fn count(_: &mut [u8], _: &mut [u64; 25]) {
        (SEEN.set(SEEN.get() + 1), FAULT.set(Some(count)));
    }
    FAULT.set(Some(count));
    assert_eq!(SecretKey::<Ty>::from_secret(&mut stream(48, 96, &[]), options(Backend::Avx512)).unwrap_err(), Error::Sampler);
    assert_eq!((FAULT.take().is_some(), SEEN.get()), (true, 200));
}
/// The trial compares whole keys: here the first or the last bytes are equal.
#[test]
fn trial_compares_all() {
    let (o, p) = (options(Backend::Avx512), <To as crate::keys::sealed::Sealed>::PLAN);
    let (sk, fresh) = (key::<To>(0, o), vec![0xb1; SALT + p.mb]);
    for at in [0, To::KEY_BYTES - 1] {
        let other = |x: u16| PublicKey::<To>::from_bytes([&x.to_le_bytes(), &sk.public().as_bytes()[2..]].concat()).unwrap();
        let near = |pk: &PublicKey<To>| pk.seal(&fresh, o).is_ok_and(|(ct, k)| k.expose()[at] == refusal(&sk, &ct)[at]);
        assert_eq!(sk.trial(&(0..).map(other).find(near).unwrap(), o), Err(Error::Malformed));
    }
}
/// Every part runs once, also when work is offered from within work, and a panic gets out.
#[test]
fn helpers() {
    use crate::scheme::{both, parallel, share};
    for (threads, n) in [1, 2, 5].into_iter().flat_map(|t| (0..200).map(move |n| (t, n))) {
        let (mut a, mut b, mut rooms) = (vec![0; n], vec![0; 9 * n], [0; 3]);
        let inner = |x: &mut [u8]| parallel(x, |x| *x += 1);
        crate::sys::crew(threads, || {
            both(|| share(&mut rooms, &mut a, |r, x| (*r, *x) = (*r + 1, *x + 1)), || parallel(b.chunks_mut(9), inner))
        });
        assert!(a.iter().chain(&b).all(|x| *x == 1) && rooms.iter().sum::<usize>() == n && (threads > 1 || rooms[2] == n / 3));
    }
    assert!((0..2).all(|_| crate::sys::processors() == std::thread::available_parallelism().unwrap().get().min(64)));
    let cut = |most| [0, 1, 2, 5, 65].map(|threads| Options { threads, ..Options::default() }.cut(most));
    assert_eq!([cut(|| 1), cut(|| 3), cut(|| 200)], [[1; 5], [1, 1, 2, 3, 3], [1, 1, 2, 5, 64]]);
    let all = std::sync::Barrier::new(5);
    crate::sys::crew(5, || parallel(0..5, |_| _ = all.wait()));
    assert_eq!(Options { threads: 5, ..Options::default() }.hands(), 5);
    // helpers that sleep are woken and know their crew, which also serves a call inside a call
    let (all, hands) = (std::sync::Barrier::new(2), crate::sys::hands);
    let late = || (std::thread::sleep(std::time::Duration::from_millis(50)), parallel(0..2, |_| assert!((all.wait(), hands()).1 == 2))).1;
    crate::sys::crew(2, || assert!(hands() == 2 && (late(), crate::sys::crew(3, hands), hands()) == ((), 2, 2)));
    for n in 0..9 {
        // three threads take the first three parts
        let all = std::sync::Barrier::new(3);
        let fail = |x| {
            if x < 3 && (all.wait(), false).1 || x == n {
                std::panic::resume_unwind(Box::new(0))
            }
        };
        assert!(
            std::panic::catch_unwind(|| crate::sys::crew(3, || {
                parallel(0..9, fail);
                std::process::abort()
            }))
            .is_err()
                && crate::sys::hands() == 1
        );
    }
}
/// The count follows the processors on which the thread may run.
#[test]
#[allow(unsafe_code)]
#[cfg(target_os = "linux")]
fn one_processor() {
    extern "C" {
        fn sched_getcpu() -> i32;
        fn sched_setaffinity(thread: i32, n: usize, set: &[u64; 16]) -> i32;
    }
    let (mut set, here) = ([0; 16], unsafe { sched_getcpu() } as usize);
    set[here / 64] = 1 << (here % 64);
    let pinned = move || (crate::sys::processors(), unsafe { sched_setaffinity(0, 128, &set) }).1 == 0 && crate::sys::processors() == 1;
    assert!(std::thread::spawn(pinned).join().unwrap());
}
/// A key stays in a forked child.
#[test]
#[cfg(target_os = "linux")]
fn key_in_child() {
    child(|sk: Pair<To>, _| sk)
}
#[allow(unsafe_code)]
#[cfg(target_os = "linux")]
fn child<R: KemSet>(f: fn(Pair<R>, Options) -> Pair<R>) {
    extern "C" {
        fn fork() -> i32;
        fn waitpid(p: i32, s: *mut i32, o: i32) -> i32;
        fn _exit(s: i32) -> !;
    }
    let o = options(Backend::Avx512);
    let (_, sk, ct) = line::<R>(0, o);
    let sk = f(sk, o);
    let (key, child, mut status) = (sk.decapsulate(&ct, o).unwrap(), unsafe { fork() }, 0);
    if child == 0 {
        unsafe { _exit(40 + sk.decapsulate_or_refuse(&ct, o).is_ok_and(|x| x.is_some_and(|x| x.expose() == key.expose())) as i32) }
    }
    assert!(child > 0 && unsafe { waitpid(child, &mut status, 0) } == child && status == 41 << 8);
}
struct Permute;
impl Job for Permute {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let raw: Vec<_> = stream(1600, 88, &[]).as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect();
        let mut a = core::array::from_fn(|i| s.ld64(&raw, 8 * i));
        s.keccak8(&mut a);
        for l in 0..8 {
            let mut one = core::array::from_fn(|i| raw[8 * i + l]);
            let mut two = one;
            (crate::scheme::keccak::keccak1(&mut one), s.sponge(&mut two, &[[0; 136]], &mut []));
            assert!(one == two && one == a.map(|a| s.to64(a)[l]));
        }
        for turn in 0..[0, 1, 0, 0, 8][S::DRAW] {
            let turned = |a: [S::V; 25]| a.map(|x| s.to64(x).map(|x| x.rotate_left(turn)));
            let mut x = crate::scheme::scratch::<u64>(200, Memory::BestEffort).unwrap();
            x.copy_from_slice(turned(a).as_flattened());
            (s.keccak8_turned(x.as_chunks_mut().0.try_into().unwrap(), turn as usize), s.keccak8(&mut a));
            assert!(*x == *turned(a).as_flattened());
        }
        let lane = |l: u64| {
            raw[l as usize..].iter().step_by(8).fold(0x9e37_79b9_7f4a_7c15 ^ 2 * l ^ (2 * l + 1) << 32, |o, x| {
                (o ^ x ^ (o ^ x) >> 32).wrapping_mul(1u64.wrapping_sub(1 << 21)).rotate_left(29)
            })
        };
        assert_eq!(s.run(|| checksum(s, &raw)), (0..8).fold(0, |o, l| (o ^ lane(l)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29)));
        assert!(s
            .run(|| s.to64(s.ones8(s.ld64(&raw, 0))))
            .iter()
            .zip(&raw)
            .all(|(a, b)| a.to_le_bytes() == b.to_le_bytes().map(|x| x.count_ones() as u8)));
        // parts and outputs around the ends of blocks
        let text = stream(700, 89, &[]);
        for (n, cut, out) in (0..420).chain([700]).flat_map(|n| [0, 1, 135, 136, 300].map(|c| (n, c.min(n), n / 2 + c))) {
            let (mut x, mut y) = (vec![0; out], [0; 700]);
            xof_by(s, &mut x, 5, &[&text[..cut], &[], &text[cut..n]]);
            xof(&mut y, 5, &text[..n].chunks(1).collect::<Vec<_>>());
            assert!(x == y[..out]);
        }
    }
}
#[test]
fn permutations() {
    here().for_each(|b| dispatch(b, Permute))
}

/// Syndromes and table of l words of t places; with 'crowd' that many first columns are in use, and no other.
struct Product(usize, usize, usize, usize);
impl Job for Product {
    type Out = (Vec<u8>, Vec<u64>);
    fn run<S: Lanes>(self, s: S) -> Self::Out {
        let Product(k, t, l, crowd) = self;
        let (mut raw, mut y, mut table) = (stream(8 * l * t, 93, &[]), vec![0; l * k / 8], vec![0; 4096]);
        raw.chunks_mut(8).enumerate().take(crowd).for_each(|(n, x)| x.copy_from_slice(&(k + n / t * t).to_le_bytes()));
        raw[8 * crowd..].chunks_mut(8).filter(|_| crowd > 0).for_each(|x| x[1..].fill(0));
        let w = Drawn::new(s, k, t, &raw);
        let mut sums = [0; 5];
        syndromes(s, k, l, Memory::BestEffort, 2 + k / 64 % 2, &Matrix::new(k, &[7; 40], &[9]), &w, &mut y, &mut table, &mut sums[1..])
            .unwrap();
        sums[0] = s.run(|| checksum(s, &[]));
        assert!(sound(s, 0, &[], &table, &sums).is_ok() && sums[1] != 0 && sums[3] != 0);
        (y, table)
    }
}
/// The backends agree on sizes around the ends of blocks and pieces, and when the columns in use are crowded.
#[test]
fn products() {
    let sizes = [
        (64, 2, 9, 0),
        (1024, 5, 70, 0),
        (1088, 5, 70, 0),
        (1280, 5, 70, 0),
        (1344, 5, 70, 0),
        (2048, 5, 17, 0),
        (4096, 17, 64, 0),
        (4160, 17, 65, 0),
        (11968, 33, 96, 0),
        (12032, 33, 97, 0),
        (12096, 25, 128, 0),
        (12160, 25, 112, 0),
        (8192, 60, 33, 1024),
        (8192, 60, 33, 1980),
    ];
    for (k, t, l, crowd) in sizes {
        let want = dispatch(Backend::Portable, Product(k, t, l, crowd));
        here().for_each(|b| assert!(dispatch(b, Product(k, t, l, crowd)) == want, "{b:?} {k}"));
    }
}

/// Digests of rows.
struct Long<'a>(&'a [u8], Plan);
impl Job for Long<'_> {
    type Out = ();
    fn run<S: Lanes>(self, s: S) {
        let (p, m, lines) = (self.1.a, Matrix::new(self.1.a.k, self.0, self.1.id()), more("row", self.1.id));
        let (id, mut x) = (core::array::from_fn::<_, 8, _>(|i| lines[i % 4][0].parse().unwrap()), vec![[0; 8]; m.kept()]);
        s.run(|| _ = m.strings(s, p.k / 64, s.ld64(&id, 0), &mut x));
        (0..8).for_each(|i| {
            assert_eq!(
                hex(&stream(16, 13, &[&x.iter().flat_map(|x| x[i].to_le_bytes()).collect::<Vec<_>>()[..(p.k + p.l).div_ceil(8)]])),
                lines[i % 4][1]
            )
        });
    }
}
#[test]
fn self_test() {
    use crate::scheme::matrix::{Known, KNOWN};
    for b in here() {
        assert_eq!(dispatch(b, Known(KNOWN)), Ok(()));
        (0..128).step_by(32).for_each(|n| assert_eq!(dispatch(b, Known(KNOWN ^ 1 << n)), Err(Error::SelfTest)));
    }
    static RECORD: AtomicU8 = AtomicU8::new(0);
    let (h, mut r) = (Hedge::new(&mut core::array::from_fn(|i| i as u8), Memory::BestEffort).unwrap(), Draws { i: 1, n: 0 });
    for o in here().map(options) {
        let (sk, pk) = (0..9).find_map(|_| SecretKey::<To>::generate(&h, &mut r, o).ok()).unwrap();
        let ct = pk.encapsulate(&h, &mut r, o).unwrap().0;
        // each result that is checked
        for n in 0..18 {
            SELF.set(Some((&RECORD, n)));
            assert_eq!(dispatch(o.backend, Known(KNOWN)), Err(Error::SelfTest), "{n}");
        }
        let got = [
            SecretKey::<To>::generate(&h, &mut r, o).err(),
            SecretKey::<To>::restore(&mut sk.expose().to_vec(), o).err(),
            pk.encapsulate(&h, &mut r, o).err(),
            sk.decapsulate(&ct, o).err(),
        ];
        assert_eq!(got, [Some(Error::SelfTest); 4]);
        // once passed, it does not run again on this back end
        for n in [999, 0] {
            SELF.set(Some((&RECORD, n)));
            assert!(sk.decapsulate(&ct, o).is_ok());
        }
        SELF.set(None);
    }
}
thread_local!(/** A record of passed self-tests for this thread, and the result to damage. */ static SELF: std::cell::Cell<Option<(&'static AtomicU8, usize)>> = const { std::cell::Cell::new(None) });
/// Where the depth of the stack is checked, the self-test runs in every call.
#[inline(never)]
pub(crate) fn passed() -> Option<&'static AtomicU8> {
    if bare() {
        Some(Box::leak(Box::default()))
    } else {
        SELF.get().map(|x| x.0)
    }
}
pub(crate) fn spoil<const N: usize>(sums: &mut [[u64; N]]) {
    if let Some((_, n @ ..18)) = SELF.get() {
        sums[n / 2][n % 2] ^= 1
    }
}
/// The matrix seed of vector 0.
fn seed<R: KemSet>() -> Vec<u8> {
    stream(40, 16, &[&[R::ID], &stream(ROOT, 21, &[&[R::ID], &stream(48, 0, &[&[R::ID], &[0; 5]])])])
}
/// The first and last rows and slot strings, on all back ends.
#[test]
fn row_lines() {
    fn one<R: KemSet>(b: Backend) {
        dispatch(b, Long(&seed::<R>(), R::PLAN))
    }
    for b in here() {
        each_set!(one(b) Tk Tl Tm Tn To);
    }
}
