//! The hash function, randomness and memory.
use super::*;

#[test]
fn shake256() {
    let mut o = [0; 32];
    xof(&mut o, b'a', &[b"b", b"", b"c"]);
    assert_eq!(hex(&o), "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739");
    let (mut all, x) = ([0; 2100], [0xa3; 600]);
    for (a, n) in all.chunks_mut(300).zip([134, 135, 136, 137, 271, 272, 599]) {
        xof(a, 0xa3, &[&x[..n / 3], &x[n / 3..n]]);
    }
    xof(&mut o, all[0], &[&all[1..]]);
    assert_eq!(hex(&o), "da6c44eeb65f9e92860ba895ad1519d438d979289864baaff41125fa31093a53");
    xof(&mut o, 0xa3, &[&x[..199]]);
    assert_eq!(hex(&o), "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d");
}

/// Whether about half of the bits differ.
fn apart(a: &[u8], b: &[u8]) -> bool {
    let d: usize = a.iter().zip(b).map(|(a, b)| (a ^ b).count_ones() as usize).sum();
    a.len() == b.len() && d * 10 > 24 * a.len() && d * 10 < 56 * a.len()
}
#[test]
fn system_source() {
    for mut s in SystemEntropy::new().into_iter().chain([SystemEntropy::without_rdseed()]) {
        let (mut a, mut b) = ([0; 88], [0; 88]);
        s.draw(&mut a).and(s.draw(&mut b)).unwrap();
        assert!(apart(&a[..32], &b[..32]) && apart(&a[32..72], &b[32..72]) && a[72..80] != b[72..80] && a[80..] != b[80..]);
    }
}
#[test]
fn dead_processor_source() {
    use crate::entropy::processor_words;
    let (mut o, mut n) = ([0; 40], 0);
    assert!(
        processor_words(&mut o, |_| false).is_err()
            && processor_words(&mut o, |x| {
                *x = 3;
                true
            })
            .is_err()
    );
    processor_words(&mut o, |x| {
        n += 1;
        *x = n / 3;
        n % 2 == 0
    })
    .unwrap();
    assert_eq!([o[0], o[8], o[16], o[24], o[32]], [0, 1, 2, 3, 4]);
}
/// A dead source is an error. With a stuck one, the hedging key still changes keys and ciphertexts.
#[test]
fn dead_and_stuck_sources() {
    struct Stuck(Result<(), Error>);
    impl Entropy for Stuck {
        fn draw(&mut self, out: &mut [u8; DRAW_BYTES]) -> Result<(), Error> {
            out.fill(0);
            self.0
        }
    }
    let o = options(Backend::Avx512);
    assert_eq!(Hedge::new(&mut [7; 48], o.memory).unwrap_err(), Error::Hedge);
    let hedges = [1, 2].map(|x| Hedge::new(&mut core::array::from_fn(|i| x ^ i as u8), o.memory).unwrap());
    let generate = |h, source| SecretKey::<ShannonKem1>::generate(h, &mut Stuck(source), o);
    let [a, b] = hedges.each_ref().map(|h| generate(h, Ok(())).unwrap().1);
    let [x, y] = hedges.each_ref().map(|h| a.encapsulate(h, &mut Stuck(Ok(())), o).unwrap().0);
    assert!(apart(a.as_bytes(), b.as_bytes()) && apart(&x, &y));
    assert_eq!(generate(&hedges[0], Err(Error::Entropy)).unwrap_err(), Error::Entropy);
    assert_eq!(a.encapsulate(&hedges[0], &mut Stuck(Err(Error::Entropy)), o).unwrap_err(), Error::Entropy);
}

#[test]
fn pages_are_not_shared() {
    use crate::sys::{Buf, Keep};
    let go = || {
        (0..2000).all(|_| {
            Buf::<u8>::new(1, Memory::BestEffort, Keep::ZeroInChild).is_ok_and(|mut b| {
                core::mem::replace(&mut b[0], 1) == 0 && (std::thread::yield_now(), core::hint::black_box(&mut b)[0]).1 == 1
            })
        })
    };
    std::thread::scope(|s| {
        let all = [s.spawn(go), s.spawn(go)];
        (0..).take_while(|_| !all.iter().all(|t| t.is_finished())).for_each(|_| (crate::release_memory(), std::thread::yield_now()).0);
        all.into_iter().for_each(|t| assert!(t.join().unwrap()))
    });
}
