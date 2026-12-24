#![cfg(feature = "testing")]
use crate::field::Field;
use crate::matrix::{Mat, Order, NONE};
use crate::shake::{hash, stream, Sponge};
use crate::*;

fn digest(x: &[u8]) -> String {
    let mut s = Sponge::default();
    s.absorb(x);
    hex(&s.squeeze(8))
}
fn session(par: Params) -> Result<(Key, Vec<u8>, Key), Error> {
    let sk = keygen(par, &[0; 32])?;
    encaps(par, &[0; 32], &mut &sk.bytes()[..par.public_len()]).map(|(ct, key)| (sk, ct, key))
}
#[test]
fn shake_and_field() {
    assert_eq!(digest(b""), "46b9dd2b0ba88d13");
    for f in [5, 13, 17, 29, 37].map(Field::new) {
        let p = f.p as u16;
        assert!((0..=u16::MAX).all(|x| f.divide(x) == (x / p, (x % p) as u8) && f.reduce(x) == (x % p) as u8));
        assert!((1..f.p).all(|x| f.mul(x, f.inverse(x)) == 1 && f.add(x, f.neg(x)) == 0) && f.inverse(0) | f.neg(0) == 0)
    }
}
/// Compares with the output of the second program, tools/second.rs. MOST=m skips the sets with n > m.
#[test]
fn vectors() {
    let (mut now, mut seen) = (None, [0; 5]);
    for x in include_str!("vectors.txt").lines().map(|l| l.split(' ').collect::<Vec<_>>()) {
        let n = |i: usize| x[i].parse::<usize>().unwrap();
        if x[0] == "set" && n(2) > std::env::var("MOST").map_or(9999, |x| x.parse().unwrap()) {
            now = None
        } else if x[0] == "set" {
            let par = Params::toy([1, 2, 3, 4, 6, 7].map(n), Some(n(5) as u64), false);
            now = session(par).ok().map(|s| (par, s));
            let Some((_, (sk, ct, key))) = &now else {
                assert!(x[8] == "stop", "{x:?}");
                seen[0] += 1;
                continue;
            };
            let read = decaps(par, &mut sk.bytes(), &mut &ct[..]).unwrap();
            assert!([par.public_len(), sk.bytes().len(), ct.len()] == [9, 10, 11].map(n), "{x:?}");
            assert!(
                [digest(sk.bytes()), digest(ct), hex(&key.bytes()[..8]), hex(&read.bytes()[..8])] == [15, 17, 19, 21].map(|i| x[i]),
                "{x:?}"
            );
            let [ga, gram] = [(&sk.bytes()[n(9) + 64..], 0), (&ct[wire::size(par.objects()[2])..], 1)].map(|(x, gram)| {
                let (marks, mut m) = par.chart(x, gram).unwrap();
                steady::turn(par.f, &mut m, &marks, [[1, par.f.p - 1][gram], 1]);
                m
            });
            let sets = steady::decrypt(&par, &ga, &steady::back(par.f, &ga).unwrap(), &par.body(ct).unwrap().1, &gram);
            assert!(sets.iter().map(|x| x.1 == 0).eq(x[25].bytes().map(|x| x == b'-')), "{x:?}");
            seen[1 + (x[23] == "true") as usize] += 1
        } else if let Some((par, (sk, ct, _))) = &now {
            let mut bad = ct.clone();
            bad[n(1)] ^= n(2) as u8;
            assert!(hex(&decaps(*par, &mut sk.bytes(), &mut &bad[..]).unwrap().bytes()[..8]) == x[4] && x[6] == "false", "{x:?}");
            seen[3 + (x[8] == "true") as usize] += 1
        }
    }
    println!("aborts, decapsulation failures, equal keys, modified ciphertexts without and with a matching candidate: {seen:?}");
    let counts = [seen[..3].iter().sum::<i32>(), seen[3..].iter().sum()];
    println!("examples and modified ciphertexts: {counts:?}");
    assert!(!seen.contains(&0) && (counts == [172, 388] || std::env::var("MOST").is_ok()))
}
#[test]
fn refuses_malformed_keys_and_lengths() {
    let par = Params::toy([37, 36, 7, 3, 252, 4096], Some(1), false);
    let ((sk, ct, _), l) = (session(par).unwrap(), par.public_len());
    let why = |sk: &[u8], ct: &[u8]| decaps(par, &mut { sk }, &mut { ct }).err().map(|e| e.why());
    assert!(why(sk.bytes(), &ct[1..]) == Some(Abort::Short) && why(sk.bytes(), &[&ct[..], &[0]].concat()) == Some(Abort::Long));
    // Changes the set byte, a bit of P, a padding bit, a triple and a padding symbol; then the last three and a bit in Delta.
    for (at, x) in
        [(1, 1), (66, 1), (69, 128), (71, 255), (l - 1, 64), (l + 65, 128), (l + 67, 255), (sk.bytes().len() - 1, 64), (l + 64, 1)]
    {
        let mut bad = sk.bytes().to_vec();
        bad[at] = if x == 255 { x } else { bad[at] ^ x };
        assert!(why(&bad, &ct) == Some(Abort::Invalid), "{at}");
        assert!(encaps(par, &[0; 32], &mut &bad[..l]).is_err() == (at < l))
    }
    assert!(why(&[&sk.bytes()[..l], &vec![0; par.secret_len() - l]].concat(), &ct) == Some(Abort::Invalid));
    let other = |hedge| encaps(par, &[hedge; 32], &mut &sk.bytes()[..l]).unwrap().0;
    assert!(other(0) == ct && other(1) != ct && keygen(par, &[1; 32]).unwrap().bytes() != sk.bytes())
}
/// Compares `exact` with ordinary elimination, on matrices of low rank with zero rows and columns.
#[test]
fn exact_at_every_rank() {
    let f = Field::new(5);
    for (seed, [r, k, c]) in [[9, 3, 7], [40, 40, 40], [300, 17, 70], [300, 290, 333], [530, 520, 100], [70, 0, 9]].into_iter().enumerate()
    {
        let draw = |t: u8, r: usize, c: usize| {
            Mat::of(r, c, |i| {
                hash(t, seed as u8, &[&i.to_le_bytes()], &[], c).iter().map(|x| x % 5 * (i % 7 > 0) as u8).collect::<Vec<_>>()
            })
        };
        let (mut a, mut basis) = (draw(0, r, k).times(f, &draw(1, c, k).t()), Vec::<(usize, Vec<u8>)>::new());
        let free: Vec<bool> = (0..r)
            .map(|i| {
                let y = basis.iter().fold(a[i].to_vec(), |y, (j, b)| f.sum(1, &y, f.neg(y[*j]), b));
                y.iter().position(|x| *x > 0).map(|j| basis.push((j, f.times(f.inverse(y[j]), &y)))).is_none()
            })
            .collect();
        let piv = a.exact(f, r, c);
        assert!((0..r).all(|i| free[i] == (piv[i] == NONE) && free[i] == a[i].iter().all(|x| *x == 0)))
    }
}
#[test]
fn orders_fall_by_integer_and_index() {
    for n in [1, 2, 37, 300] {
        let x: Vec<u8> =
            stream(0, 0, &[], &[], 46 * n).iter().enumerate().map(|(i, x)| x & if i % 46 % 15 == 0 { 129 } else { 0 }).collect();
        let (m, mut o) = (Order::new(&x, 46).route(Mat::of(n, 2, |i| (i as u16).to_le_bytes())), (0..n).collect::<Vec<_>>());
        o.sort_by_key(|&i| std::cmp::Reverse((&x[46 * i..][..46], i)));
        assert!((0..n).all(|i| m[i] == (o[i] as u16).to_le_bytes()))
    }
}
/// With the system's randomness, the health tests pass and both parties get the same key.
#[test]
fn fresh_session() {
    let par = Params::toy([37, 628, 100, 99, 252, 4096], None, false);
    let (sk, ct, key) = session(par).unwrap();
    assert!(decaps(par, &mut sk.bytes(), &mut &ct[..]).unwrap().bytes() == key.bytes())
}
/// Adding 1 to any one symbol of a ciphertext, with the correct tag, gives the implicit rejection key.
#[test]
fn every_symbol_counts() {
    let par = Params::toy([37, 14, 3, 3, 252, 4096], Some(2), false);
    let ((sk, ct, key), body) = (session(par).unwrap(), crate::wire::size(par.objects()[2]));
    let (pk, z) = sk.bytes().split_at(par.public_len());
    let id = hash(7, 252, &[], &[&shake::pieces(8, 252, &[], pk)], 64);
    assert!(decaps(par, &mut sk.bytes(), &mut &ct[..]).unwrap().bytes() == key.bytes());
    for (at, d) in (2..body).step_by(2).chain((body + 1..ct.len() - 272).step_by(2)).flat_map(|i| [1, 37, 1369].map(|d| (i, d))) {
        let (mut bad, v) = (ct.clone(), u16::from_le_bytes([ct[at], ct[at + 1]]));
        bad[at..at + 2].copy_from_slice(&(v - v / d % 37 * d + (v / d + 1) % 37 * d).to_le_bytes());
        let no = hash(5, 252, &[&id[..32], &z[..64]], &[&hash(11, 252, &[&id], &[&shake::pieces(16, 252, &id[..32], &bad)], 272)], 64);
        assert!(decaps(par, &mut sk.bytes(), &mut &bad[..]).unwrap().bytes() == no, "{at} {d}")
    }
}
/// A proper subspace of the space in the ciphertext must not compare equal to it.
#[test]
fn equal_needs_full_rank() {
    let (f, public) = (
        Field::new(37),
        Mat::of(4, 7, |i| [[1, 0, 0, 5, 6, 7, 8], [0, 1, 0, 9, 1, 2, 3], [0, 0, 1, 4, 4, 4, 4], [0, 0, 0, 3, 2, 1, 0]][i]),
    );
    let equal = |x: [[u8; 4]; 4], r| steady::equal(f, &Mat::of(r, 4, |i| x[i]).times(f, &public), &public, wire::split(&[255; 3], 7));
    let [a, b, c] = [[1, 2, 3, 0], [0, 5, 1, 0], [7, 7, 7, 1]];
    assert!([3, 4]
        .iter()
        .all(|&r| equal([a, b, [9, 0, 0, 0], c], r) == 255 && equal([a, b, [1, 7, 4, 0], c], r) == 0 && equal([a, b, c, c], r) == 0));
    assert!(equal([a, b, [9, 0, 0, 0], a], 4) == 0)
}
#[test]
fn lengths() {
    let p = Params::ekem();
    assert_eq!([p.public_len(), p.secret_len(), p.text_len()], [26764026, 30176758, 10248940])
}
/// Known digests of secret keys, for the set byte 253.
#[test]
fn known_secret_keys() {
    let all = [
        (37, 64, 9, 1, "3a5f98d608f558a1"),
        (5, 50, 7, 1, "11c66f9593364cfc"),
        (5, 50, 7, 9, "ad6deae8e6318631"),
        (37, 680, 100, 1, "3f0cf4bc96514a2a"),
    ];
    for (p, n, w, seed, sk) in all {
        assert_eq!(digest(keygen(Params::toy([p, n, w, 3, 253, 4096], Some(seed), false), &[0; 32]).unwrap().bytes()), sk)
    }
}
/// Some signed permutations map a pair of positions to a pair, which gives a sparse column. KeyGen must not abort on them.
#[test]
fn every_mask_serves() {
    assert!((0..60).all(|seed| keygen(Params::toy([37, 600, 12, 3, 252, 4096], Some(seed), false), &[0; 32]).is_ok()))
}
/// The ciphertext for K = 0 is accepted only with its tag, and the correct spaces only in their unique encoding.
#[test]
fn one_text_for_one_key() {
    let par = Params::toy([37, 36, 7, 3, 252, 4096], Some(1), false);
    let (f, g, sk, body) = (par.f, 14, keygen(par, &[0; 32]).unwrap(), wire::size(par.objects()[2]));
    let ((id, s), mut ct) = (par.public(&sk.bytes()[..par.public_len()]).unwrap(), vec![]);
    steady::publish(f, par.pairs(&id, s, &[0; 2]).unwrap().0, &mut ct).unwrap();
    ct.extend(par.tau(&id, &[0; 2]));
    let taken = |ct: &[u8]| {
        let yes = hash(4, 252, &[&id[..32]], &[&hash(11, 252, &[&id], &[&shake::pieces(16, 252, &id[..32], ct)], 272)], 64);
        decaps(par, &mut sk.bytes(), &mut { ct }).unwrap().bytes() == yes
    };
    let changed = |at: usize, d: u16| [&ct[..at], &(u16::from_le_bytes([ct[at], ct[at + 1]]) + d).to_le_bytes(), &ct[at + 2..]].concat();
    let small = |from: usize| (from..).step_by(2).find(|&i| ct[i + 1] < 50).unwrap();
    assert!(taken(&ct) && ct[..4] == [255, 63, 0, 0] && ct[body..body + 2] == [0, 0]);
    // Changes the tag; then in each object adds p^3 to a triple, changes a padding symbol, and sets a padding bit.
    let all = [
        (small(ct.len() - 272), 1),
        (small(4), 50653),
        (small(body + 2), 50653),
        (body - 2, 1369),
        (ct.len() - 274, 1369),
        (2, 1 << 15),
        (body, 1 << 15),
    ];
    assert!(!all.iter().any(|&(at, d)| taken(&changed(at, d))));
    // Other encodings of the same spaces: V with column G as a pivot instead of G-1, and Gamma with its last pair exchanged.
    let (mut v, mut s, marks) = (par.body(&ct).unwrap().1, par.chart(&ct[body..], 1).unwrap().1, wire::bits(&[g - 1], g));
    (0..=g).for_each(|i| v[i].swap(g - 1, g));
    steady::turn(f, &mut s, &marks, [1, 36]);
    [&mut v, &mut s].into_iter().for_each(|x| x.solve(f, 0..g, 0..g, true, (0, 0)).unwrap());
    let [mut a, mut b] = [vec![], ct[..body].to_vec()];
    wire::write(
        f,
        &[vec![255; g - 1], vec![0, 255], vec![0; g - 1]].concat(),
        &(0..=g).map(|i| &v[i][g..]).collect::<Vec<_>>().concat()[..g * (g + 2)],
        &mut a,
    );
    wire::write(f, &marks, &(0..g).map(|i| &s[i][g + i..2 * g]).chain((0..g).map(|i| &s[i][2 * g..])).collect::<Vec<_>>().concat(), &mut b);
    assert!(!taken(&[&a, &ct[body..]].concat()) && !taken(&[&b, &ct[ct.len() - 272..]].concat()))
}
