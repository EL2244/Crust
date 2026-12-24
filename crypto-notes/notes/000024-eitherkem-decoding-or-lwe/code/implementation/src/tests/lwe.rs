//! The LWE component alone.
use super::*;

#[test]
fn self_test() {
    assert_eq!(hex(&selftest::ANSWER.to_be_bytes()), lines("self")[0][0]);
    println!("back ends under test: {:?}", Vec::from_iter(backends().iter().map(|o| Cpu::new(o.backend))));
    assert!(backends().into_iter().all(|o| How::new(L1::PLAN, o).is_ok()));
}
/// The identifiers and lengths that the paper prints.
#[test]
fn lengths() {
    fn row<R: KemSet>() -> ([u8; 2], [usize; 5]) {
        (R::IDS, [R::PUBLIC_KEY_BYTES, R::CIPHERTEXT_BYTES, R::PLAN.pk(), R::PLAN.ct(), R::KEY_BYTES])
    }
    assert_eq!(row::<L1>(), ([0xb7, 0xc1], [749_264, 703_147, 79_912, 80_560, 32]));
    assert_eq!(row::<L3>(), ([0xb4, 0xc3], [1_649_232, 1_489_652, 133_160, 107_288, 32]));
    assert_eq!(row::<L5>(), ([0xb6, 0xc5], [3_078_864, 2_870_276, 208_040, 134_042, 48]));
    assert_eq!(SECRET_KEY_BYTES, 160);
}
#[test]
fn examples() {
    assert_eq!(hex(&packed(&[1, 2, 3, 4, 5, 6, 7, 8])), "0140000c000250000cc0014000");
    let all: Vec<i16> = (0..8192).flat_map(|x| [x; 8]).collect();
    assert_eq!(unpack(&packed(&all)), all);

    let mut column = [8191, 5, 8191, 8191];
    replace(&mut column, &[8191, 7, 9]);
    assert_eq!(column, [7, 5, 9, 0]);
    let mut column: [i16; 600] = from_fn(|i| 8190 + [0, 255, 256, 599].contains(&i) as i16);
    replace(&mut column, &[1, 2, 8191, 3, 4]);
    assert_eq!([0, 1, 255, 256, 599].map(|i| column[i]), [1, 8190, 2, 3, 4]);

    const TINY: Plan = Plan { n: 2, counts: [1, 2, 1, 0], ..*L1::PLAN };
    for o in backends() {
        let vector = sample(How::untested(&TINY, o), 1, &mut |out| out.copy_from_slice(narrow(&[9u32, 1 << 31, 10, 3]))).unwrap();
        assert_eq!(*vector, [-2, 0, 1, -1]);
    }
}
#[test]
fn residues() {
    let near = (-16386..=16386).flat_map(|k| [k * 8191, k * 8192]).flat_map(|x: i32| x - 2..=x + 2);
    for x in near.chain(-20000..20000).chain((-1 << 27..1 << 27).step_by(1009)).filter(|x| x.abs() < 1 << 27) {
        assert_eq!(reduce(x) as i32, x.rem_euclid(8191));
    }
}
#[test]
fn comparison() {
    for len in [1, 8, 47, 48, 131] {
        let a = read(&mut stream(0, &[]), len);
        assert_eq!([differ(&a, &a), differ(&vec![0; len], &vec![0xff; len])], [0, 0xff]);
        for bit in 0..8 * len {
            let mut b = a.clone();
            b[bit / 8] ^= 1 << (bit % 8);
            assert_eq!(differ(&a, &b), 0xff);
        }
    }
    let long = vec![0; L5::PLAN.ct()];
    (0..long.len()).rev().step_by(61).for_each(|at| assert_eq!(differ(&long, &flipped(&long, at)), 0xff));
}
/// A change of bit 0 in any byte is rejected, on a small set; at full size, a change by one in each z_j and each row of the numbers b.
#[test]
fn every_part_is_compared() {
    const SMALL: Plan = Plan { n: 32, blocks: 1, counts: [20, 30, 12, 2], ..*L5::PLAN }.checked();
    for p in [&SMALL, L1::PLAN, L3::PLAN, L5::PLAN] {
        let (h, mut ct) = (How::untested(p, O), vec![0; p.ct()]);
        let (sk, pk) = (0..).find_map(|i| Secret::new(h, &[i; 48]).ok()).unwrap();
        assert_eq!((pk.seal(h, &[1; SALT + MESSAGE], &mut ct).unwrap(), 0), sk.open(h, &ct).unwrap());
        // The lowest bit of number 8 i is bit 0 of byte 13 i.
        let some = (0..LB)
            .flat_map(|j| [j * p.n + j * (p.n - 8) / 15, (LB * p.n + j * p.la).next_multiple_of(8)])
            .map(|number| HEAD + number / 8 * 13);
        for at in if p.n == SMALL.n { Vec::from_iter(0..p.ct()) } else { some.collect() } {
            assert_eq!(sk.open(h, &flipped(&ct, at)).unwrap().1, 0xff, "byte {at}");
        }
    }
}
/// Every value of a number b, beside z = 0, z = 8191 (which counts as 0) and the largest products.
#[test]
fn decoding() {
    const P: Plan = Plan { n: 2720, la: 16, ..*L1::PLAN };
    for (z, v) in [(0, 1), (8191, 3), (8190, 3), (8190, -3)] {
        let (head, all) = (packed(&vec![z; LB * P.n]), Vec::from_iter(0..8192));
        for numbers in all.chunks(LB * P.la) {
            let mut message = [0; 32];
            decode(&P, &[vec![1; P.n], vec![v; P.n]].concat().repeat(P.la), &[&head[..], &packed(numbers)].concat(), &mut message);
            for (c, &b) in numbers.iter().enumerate() {
                let rest = (b as i32 - P.n as i32 * z as i32 * v as i32).rem_euclid(8191);
                assert_eq!((message[c / 8] >> (c % 8)) & 1 == 1, (2048..=6143).contains(&rest));
            }
        }
    }
}
/// All lists of zeros and ones up to length 12, and lists of the real lengths with and without ties.
#[test]
fn sorting() {
    let sorts = |cpu, mut lists: Vec<[u32; 16]>| {
        let lanes = |x: &[[u32; 16]]| -> [Vec<u32>; 16] { from_fn(|l| x.iter().map(|x| x[l]).collect()) };
        let mut want = lanes(&lists);
        want.iter_mut().for_each(|x| x.sort_unstable());
        sort(cpu, &mut lists);
        assert!(lanes(&lists) == want);
    };
    for cpu in backends().iter().map(|o| Cpu::new(o.backend)) {
        for len in 1..=12 {
            (0..1u32 << len).step_by(16).for_each(|b| sorts(cpu, (0..len).map(|i| from_fn(|l| ((b + l as u32) >> i) & 1)).collect()));
        }
        for p in PLANS {
            let mut lists = vec![[0u32; 16]; 2 * p.n];
            stream(0, &[&[p.pid]]).read(narrow_mut(lists.as_flattened_mut()));
            lists.iter_mut().zip(0..).for_each(|(x, i)| (x[0], x[1], x[2]) = (x[0] & 0xc000_0003, x[1] | 0x3fff_fffc, !i));
            sorts(cpu, lists);
        }
    }
}
#[test]
fn products() {
    let mut s = stream(0, &[b"products"]);
    let mut draw = |f: fn(i16) -> i16| -> Vec<i16> { unpack(&read(&mut s, L5::PLAN.syndrome())).into_iter().map(f).collect() };
    let (a, b) = ([draw(|x| x), draw(|_| 8191), draw(|x| x), draw(|x| x & 1)], [draw(|x| x % 7 - 3), draw(|_| -3)]);
    let (a, b) = (a.each_ref().map(|x| &x[..]), b.each_ref().map(|x| &x[..]));
    assert_eq!(dot(a[1], b[1]), -3 * 8191 * 5120);
    backends().iter().for_each(|o| assert_eq!(Cpu::new(o.backend).dots(a, b), b.map(|b| a.map(|a| dot(a, b)))));
}
#[test]
fn hashes() {
    for cpu in backends().iter().map(|o| Cpu::new(o.backend)) {
        for line in lines("hash") {
            let input = read(&mut stream(0, &[b"hash"]), line[0].parse().unwrap());
            let (a, b) = input.split_at(input.len() / 3);
            let mut s = x(cpu, 33, &[a, &[], b]);
            assert_eq!(short(&[1, 0, 135, 137, 27].map(|len| read(&mut s, len)).concat()), line[1]);
            assert!(input.is_empty() || hex(&sha3_384(cpu, input[0], &[&input[1..]])) == line[2]);
            assert_eq!(hex(&tree(cpu, 56, 0xc1, &[1, 2, 3], &input).take::<64>()), line[3]);
        }
    }
}
#[test]
fn key_check() {
    for p in PLANS {
        let good: Vec<i16> = (0..p.la * p.n).map(|i| 4096 * (i % p.n < p.n / 2) as i16).collect();
        for line in lines(&format!("check {:x}", p.pid)) {
            let ([row, count, value, other, ok], mut y) = (from_fn(|i| line[i].parse::<usize>().unwrap()), good.clone());
            (0..p.n).for_each(|i| y[row * p.n + i] = if i < count { value } else { other } as i16);
            assert_eq!(check(p, &packed(&y)), ok == 1);
        }
        for (at, value) in [0, p.n - 1, p.n, good.len() - 1].into_iter().flat_map(|at| [(at, 8190), (at, 8191)]) {
            let mut y = good.clone();
            y[at] = value;
            assert_eq!(Public::new(How::untested(p, O), [vec![0; SEED], packed(&y)].concat()).is_ok(), value == 8190);
        }
    }
}

fn lwe_vectors(p: &'static Plan, o: Options, count: usize) {
    for line in lines(&format!("lwe {:x}", p.pid)).iter().take(count) {
        let (h, mut s) = (How::untested(p, o), stream(0, &[b"half", &[p.pid], &line[0].parse::<u32>().unwrap().to_le_bytes()]));
        let ((sk, pk), mut fresh, mut ct) = (Secret::new(h, &s.take()).unwrap(), [0; SALT + MESSAGE], vec![0; p.ct()]);
        s.read(&mut fresh[..SALT + p.message()]);
        let (key, random, mut message) = (pk.seal(h, &fresh, &mut ct).unwrap(), read(&mut s, p.ct() - HEAD), vec![0; p.message()]);
        decode(p, &sk.vectors, &random, &mut message);
        assert_eq!([hex(&pk.hash), short(&ct), hex(&key[..p.kb]), hex(&message)], line[1..5]);
        assert_eq!(sk.open(h, &ct).unwrap(), (key, 0));

        let rejects = |ct: &[u8], want: &str| assert_eq!(sk.open(h, ct).map(|(k, r)| (hex(&k[..p.kb]), r)), Ok((want.into(), 0xff)));
        rejects(&[&ct[..HEAD], &random].concat(), line[5]);
        let mut numbers = unpack(&ct[HEAD..]);
        match numbers.iter().position(|x| *x == 0) {
            Some(at) => {
                assert_eq!(at.to_string(), line[6]);
                numbers[at] = 8191;
                rejects(&[&ct[..HEAD], &packed(&numbers)].concat(), line[7]);
            }
            None => assert_eq!(line[6..8], ["-", "-"]),
        }
        for (i, at) in [0, 31, 32, 39, 40, 207, 208, 271, 272, p.ct() - 1].into_iter().enumerate() {
            rejects(&flipped(&ct, at), line[8 + i]);
        }
    }
}
#[test]
fn vectors_level_1() {
    lwe_vectors(L1::PLAN, O, usize::MAX)
}
#[test]
fn vectors_levels_3_and_5() {
    PLANS[1..].iter().for_each(|p| lwe_vectors(p, O, usize::MAX))
}
#[test]
fn vectors_other_backends() {
    backends()[1..].iter().for_each(|&o| PLANS.iter().for_each(|p| lwe_vectors(p, o, 1)))
}
/// Every short value of a loaded key, the ends of its secret vectors, and the consistency test with a y that is off by one in one place.
#[test]
fn damage() {
    let h = How::untested(L1::PLAN, O);
    let ((mut sk, mut pk), ct) = (Secret::new(h, &from_fn(|i| i as u8)).unwrap(), vec![0; h.p.ct()]);
    let parts: [fn(&mut Secret) -> &mut [u8]; 2] = [|k| &mut k.short, |k| narrow_mut(&mut k.vectors)];
    for part in parts {
        let len = part(&mut sk).len();
        for at in (0..108).chain(len - 108..len) {
            part(&mut sk)[at] ^= 0x80;
            assert_eq!(sk.open(h, &ct), Err(Error::Malformed));
            part(&mut sk)[at] ^= 0x80;
        }
    }
    assert_eq!(sk.consistency_test(h, &pk), Ok(()));
    pk.bytes[SEED] ^= 1;
    assert_eq!(sk.consistency_test(h, &pk), Err(Error::Malformed));
    parts.iter().for_each(|part| part(&mut sk).fill(0));
    assert_eq!(sk.open(h, &ct), Err(Error::Malformed));
}
