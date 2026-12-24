//! The field, the matrix products and the encoding against plain arithmetic.
use crate::scheme::{code::range, coins::Stream, field::Field};
use crate::sys::{self, Base, Mat, Rows};

#[test]
fn field() {
    let p = 53u8;
    let (f, q) = (Field::new(p), p as u32);
    assert!((0..1 << 26).all(|x| f.reduce(x) as u32 == x % q) && (0..=u16::MAX).all(|x| f.reduce16(x) as u32 == x as u32 % q));
    for (x, y) in (0..p).flat_map(|x| (0..p).map(move |y| (x, y))) {
        assert!(f.add(x, y) == (x + y) % p && f.add(x, f.neg(x)) == 0 && f.neg(x) < p && f.mul(x, f.inverse(x)) == (x > 0) as u8);
        let mut z: Vec<u8> = (0..p).collect();
        f.add_multiple(&mut z, x, &vec![y; p as usize]);
        assert!((0..q).all(|i| z[i as usize] as u32 == (i + x as u32 * y as u32) % q));
    }
    assert_eq!(f.mul(f.io, f.io), p - 1);
}
/// Entries are p-1, or p-1 less a small uniform number, or uniform, so that sums pass 2^24 and come near 2^26.
#[test]
fn products() {
    let p = 53u8;
    let (f, q, most) = (Field::new(p), p as u64, ((1 << 26) / (p as usize).pow(2)).min(16400));
    for (inner, spread) in [1, 63, 5869, 9335, most].into_iter().flat_map(|n| [1, 2, 3, p].map(|s| (n, s))) {
        let (rows, columns, all, mut coins) = (13, 150, range(0, 16400), Stream::new(&[p; 64], spread, 0, inner as u32));
        let [a, b, c] = [(rows, inner), (inner, columns), (rows, columns)].map(|(m, n)| {
            let mut x = Mat::exact(m, n);
            (0..m).for_each(|i| coins.symbols(f, &mut x.row_mut(i)[..n]).unwrap());
            (0..m).for_each(|i| x.row_mut(i)[..n].iter_mut().for_each(|x| *x = p - 1 - *x % spread));
            x
        });
        let (mut packed, mut out) = (sys::Packed::default(), Mat::exact(rows, columns));
        packed.set(Rows(&b, &all[..inner], 0), columns);
        for minus in [false, true] {
            packed.product(p, minus, Rows(&a, &all[..rows], 0), Base::Other(&c, &all[..rows]), &mut out, &all[..rows]);
            for (i, j) in (0..rows).flat_map(|i| (0..columns).map(move |j| (i, j))) {
                let s = (0..inner).map(|l| a.row(i)[l] as u64 * b.row(l)[j] as u64).sum::<u64>() % q;
                assert_eq!(out.row(i)[j] as u64, (c.row(i)[j] as u64 + if minus { q - s } else { s }) % q, "{p} {inner} {spread}");
            }
        }
        assert_eq!(
            f.dot(&a.row(0)[..inner], &a.row(1)[..inner]) as u64,
            (0..inner).map(|l| a.row(0)[l] as u64 * a.row(1)[l] as u64).sum::<u64>() % q
        );
    }
}
/// Every value of either half of a group, at each of the eight places of a line; and numbers out of range.
#[test]
fn encoding() {
    let p = 53u8;
    let (q, bits) = (p as u64, (p as u64).pow(8).ilog2() as usize + 1);
    let (codec, half) = (sys::Codec::new(p, bits), q.pow(4));
    let plain = |v: &[u64]| {
        let mut o = vec![0u8; bits];
        (0..8 * bits).for_each(|i| o[i / 8] |= ((v[i / bits] >> (i % bits) & 1) as u8) << (i % 8));
        o
    };
    let (mut x, mut y, mut bytes) = ([0; 64], [0; 64], vec![0; bits]);
    for n in 0..half {
        let v: Vec<u64> = (0..8)
            .map(|i| (n + i) % 8)
            .map(|i| {
                [
                    n,
                    n * half,
                    n * half + half - 1,
                    n + half * (half - 1),
                    n * (half + 1),
                    n * half + 1,
                    n + half,
                    n * half + (n * n + 7) % half,
                ][i as usize]
            })
            .collect();
        (0..64).for_each(|i| x[i] = (v[i / 8] / q.pow(i as u32 % 8) % q) as u8);
        codec.encode(&x, &mut bytes);
        assert!(codec.decode(&bytes, &mut y) && x == y && (n % 64 > 8 || bytes == plain(&v)), "{p} {n}");
    }
    for (at, over) in (0..8).flat_map(|i| [half * half, half * half + 1, (1 << bits) - 1].map(|o| (i, o))) {
        assert!(!codec.decode(&plain(&(0..8).map(|i| over * (i == at) as u64).collect::<Vec<_>>()), &mut y));
    }
}
