//! The whole KEM, through its interface.
use super::*;

/// All fields of one line, in the order of vectors/README.md.
fn fields<R: KemSet>(i: u32, o: Options) -> Vec<String> {
    let (hedge, mut rng, h) = (hedge::<R>(), Listed::vector(R::IDS, i), How::untested(R::PLAN, o));
    let (sk, pk) = SecretKey::<R>::generate(&hedge, &mut rng, o).unwrap();
    assert_eq!(rng.next, 4);
    let (a, key_a) = pk.encapsulate(&hedge, &mut rng, o).unwrap();
    assert_eq!(rng.next, 8);
    let (b, key_b) = pk.encapsulate(&hedge, &mut rng, o).unwrap();
    assert_eq!(rng.next, 12);
    let ((a1, a2), (b1, b2), bytes) = (split::<R>(&a), split::<R>(&b), pk.to_bytes());
    let (pk1, pk2) = bytes.split_at(R::PUBLIC_KEY_BYTES - R::PLAN.pk());
    // A sender who has only the bytes, and a recipient who has only the stored key, get the same.
    let (loaded, again) = load::<R>(R::IDS, &mut sk.expose().to_vec(), o).unwrap();
    assert_eq!(again.to_bytes(), bytes);
    rng.next = 4;
    let sent = PublicKey::<R>::from_bytes(R::IDS, &bytes).unwrap().encapsulate(&hedge, &mut rng, o).unwrap();
    assert!(sent.0 == a && sent.1 == key_a);
    // The output of Decaps, after a look at what each component says on its own: `accepts` has the expected validity bits.
    let open = |c1: &[u8], c2: &[u8], accepts: [bool; 2]| {
        let (ct, key) = ([c1, c2].concat(), sk.decapsulate(&[c1, c2].concat(), o).unwrap());
        assert!(key == loaded.decapsulate(&ct, o).unwrap());
        assert_eq!([sk.first.decapsulate_or_refuse(c1, o).unwrap().is_some(), sk.second.open(h, c2).unwrap().1 == 0], accepts);
        hex(key.expose())
    };
    assert_eq!(open(a1, a2, [true; 2]), hex(key_a.expose()));
    assert_eq!(open(b1, b2, [true; 2]), hex(key_b.expose()));
    let (last, end) = (a1.len() - 1, a2.len() - 1);
    let mut all = vec![hex(sk.expose()), short(pk1), short(pk2), short(a1), short(a2), short(b1), short(b2)];
    all.extend([hex(sk.first.decapsulate(a1, o).unwrap().expose()), hex(&sk.second.open(h, a2).unwrap().0[..R::KEY_BYTES])]);
    all.extend([hex(key_a.expose()), hex(key_b.expose()), open(a1, b2, [true; 2]), open(b1, a2, [true; 2])]);
    all.extend([0, 15, 16, 40, 200, last].map(|j| open(&flipped(a1, j), a2, [false, true])));
    all.extend([0, 39, 40, 271, 272, end].map(|j| open(a1, &flipped(a2, j), [true, false])));
    let ones = [&a2[..HEAD], &vec![0xff; a2.len() - HEAD]].concat();
    all.extend([
        open(&flipped(a1, last), &flipped(a2, end), [false; 2]),
        open(a1, &vec![0; a2.len()], [true, false]),
        open(a1, &ones, [true, false]),
    ]);
    all
}
fn vectors<R: KemSet>(o: Options, count: usize) {
    let ids = hex(&R::IDS);
    for line in lines(&ids).iter().take(count) {
        let (made, i) = (fields::<R>(line[0].parse().unwrap(), o), line[0]);
        assert_eq!(made.len(), line.len() - 1, "set {ids}, vector {i}");
        made.iter().zip(&line[1..]).enumerate().for_each(|(n, (made, want))| assert_eq!(made, want, "set {ids}, vector {i}, field {n}"));
    }
}
#[test]
fn vectors_level_1() {
    vectors::<L1>(O, usize::MAX)
}
#[test]
fn vectors_level_3() {
    vectors::<L3>(O, usize::MAX)
}
#[test]
fn vectors_level_5() {
    vectors::<L5>(O, usize::MAX)
}
/// Where `ulimit -l` is too low, LOW_MEMLOCK=1 skips the parts on locked memory, here and in `memory`.
/// The bytes do not depend on the instruction set, on threads (two only where the process may use two processors) or on locked memory.
#[test]
fn vectors_other_ways() {
    for backend in [Backend::Portable, Backend::Avx2] {
        vectors::<L1>(Options { backend, ..O }, 1);
    }
    vectors::<L1>(Options { threads: 2, ..O }, 1);
    if std::env::var_os("LOW_MEMLOCK").is_none() {
        vectors::<L1>(Options { memory: Memory::Locked, ..O }, 1)
    }
}
/// A key made on one back end loads on every other, and all give one key for an honest ciphertext and one for a changed one.
#[test]
fn any_back_end_for_a_key() {
    let (sk, pk, ct, key, _) = vector::<L1>(0, O);
    let (changed, all) = (flipped(&ct, 0), [Backend::Portable, Backend::Avx2, Backend::Avx512]);
    let other = sk.decapsulate(&changed, O).unwrap();
    for backend in all {
        let (loaded, again) = load::<L1>(L1::IDS, &mut sk.expose().to_vec(), Options { backend, ..O }).unwrap();
        assert!(again.to_bytes() == pk.to_bytes());
        for o in all.map(|backend| Options { backend, ..O }) {
            assert!(loaded.decapsulate(&ct, o).unwrap() == key && loaded.decapsulate(&changed, o).unwrap() == other);
        }
    }
    println!("back ends that ran: {:?}", all.map(Backend::resolve));
}

#[test]
fn system_entropy() {
    let (hedge, mut rng) = (hedge::<L1>(), SystemEntropy::new().unwrap_or_else(|_| SystemEntropy::without_rdseed()));
    println!("{rng:?}");
    let (sk, pk) = SecretKey::<L1>::generate(&hedge, &mut rng, O).unwrap();
    let mut keys = vec![];
    for _ in 0..4 {
        let (ct, key) = pk.encapsulate(&hedge, &mut rng, O).unwrap();
        assert!(sk.decapsulate(&ct, O).unwrap() == key);
        assert!(!keys.contains(&key));
        keys.push(key);
    }
}

/// Which entropy input and which part of the hedging key reaches which output.
#[test]
fn coins_reach_their_component_only() {
    type R = L1;
    let run = |change: Option<usize>, hedge: &Hedge<R>| {
        let mut rng = Listed::vector(R::IDS, 9);
        if let Some(j) = change {
            rng.inputs[j / 2][if j % 2 == 0 { 0 } else { 87 }] ^= 1;
        }
        let (sk, pk) = SecretKey::<R>::generate(hedge, &mut rng, O).unwrap();
        let (ct, _) = pk.encapsulate(hedge, &mut rng, O).unwrap();
        let (c1, c2) = split::<R>(&ct);
        [hex(&sk.expose()[..SK1]), hex(&sk.expose()[SK1..TAIL]), short(c1), short(c2)]
    };
    let (own, base) = (hedge(), run(None, &hedge()));
    assert_eq!(run(None, &own), base);
    for j in 0..16 {
        // Both ends of every input count. A new key changes the ciphertext for it too.
        let (new, moved) = (run(Some(j), &own), [[0, 2], [1, 3], [2, 2], [3, 3]][j / 4]);
        for part in 0..4 {
            assert_eq!(new[part] != base[part], moved.contains(&part), "input {}, part {part}", j / 2);
        }
    }
    let other = Hedge::new(&mut from_fn(|i| (i as u8) ^ (i == 47) as u8), O.memory).unwrap();
    let new = run(None, &other);
    assert!((0..4).all(|part| new[part] != base[part]));
}
/// Parts of two honest ciphertexts are accepted together, with a new key. A change in either part, or in both, gives a further key.
#[test]
fn mixing() {
    let (sk, pk, ct, key, mut rng) = vector::<L1>(0, O);
    let (other, second) = pk.encapsulate(&hedge(), &mut rng, O).unwrap();
    let texts = [
        ct.clone(),
        other.clone(),
        [&ct[..C2], &other[C2..]].concat(),
        [&other[..C2], &ct[C2..]].concat(),
        flipped(&ct, C2 - 1),
        flipped(&ct, C2),
        flipped(&flipped(&ct, C2 - 1), C2),
        [&flipped(&ct, C2 - 1)[..C2], &other[C2..]].concat(),
        [&other[..C2], &flipped(&ct, C2)[C2..]].concat(),
    ];
    let mut keys: Vec<SharedKey> = vec![];
    for ct in &texts {
        let key = sk.decapsulate(ct, O).unwrap();
        assert!(!keys.contains(&key));
        keys.push(key);
    }
    assert!(keys[0] == key && keys[1] == second);
}

#[test]
fn refusals() {
    type R = L1;
    let (h, hedge) = (How::untested(R::PLAN, O), hedge::<R>());
    let (mut sk, pk, ct, key, _) = vector::<R>(0, O);
    let (bytes, stored) = (pk.to_bytes(), sk.expose().to_vec());
    let id = R::IDS[0];
    assert_eq!((pk.ids(), sk.ids()), ([id, 0xc1], [id, 0xc1]));
    // the identifiers of the set
    for ids in [[id - 0x10, 0xc1], [id, 0xc3], [0xb4, 0xc1], [0xc1, id], [0xb1, 0xc1], [id, 0x52]] {
        assert_eq!(PublicKey::<R>::from_bytes(ids, &bytes).err(), Some(Error::Malformed));
        let mut copy = stored.clone();
        assert_eq!(load::<R>(ids, &mut copy, O).err(), Some(Error::Malformed));
        assert!(copy.iter().all(|&b| b == 0));
    }
    // a key of one set under the name of another: the secret keys have one length
    assert_eq!(load::<L3>(L3::IDS, &mut stored.clone(), O).err(), Some(Error::Malformed));
    assert_eq!(PublicKey::<L3>::from_bytes(L3::IDS, &bytes).err(), Some(Error::Length));
    // lengths
    for cut in [0, 1, R::PLAN.ct(), C2, ct.len() - 1] {
        assert_eq!(sk.decapsulate(&ct[..cut], O).err(), Some(Error::Length));
    }
    assert_eq!(sk.decapsulate(&[&ct[..], &[0]].concat(), O).err(), Some(Error::Length));
    assert_eq!(PublicKey::<R>::from_bytes(R::IDS, &bytes[1..]).err(), Some(Error::Length));
    assert_eq!(PublicKey::<R>::from_bytes(R::IDS, &[&bytes[..], &[0]].concat()).err(), Some(Error::Length));
    // 48 equal bytes are refused as sigma2 for their own sake, also under the check value that fits them; a check value made anew does fit
    let fitting = |sigma2: &[u8; 48]| combination::check(h, pk.first.hash(), &Secret::new(h, sigma2).unwrap().1.name);
    for at in [0, 47] {
        let mut near: [u8; 48] = from_fn(|i| 7 + (i == at) as u8);
        assert!(load::<R>(R::IDS, &mut [&stored[..SK1], &near, &fitting(&near)].concat(), O).is_ok());
        assert!(Hedge::<R>::new(&mut near, O.memory).is_ok());
    }
    // 48 equal bytes are refused as ShannonKEM's master seed too. Its crate does so before it computes anything, so no check values that fit
    // can be made here; the call without a check value shows that the refusal is for the seed's own sake.
    assert_eq!(shannonkem::SecretKey::<<R as Sealed>::First>::from_secret(&mut [7; 48], O).err(), Some(Error::Malformed));
    assert_eq!(load::<R>(R::IDS, &mut [&[7; 48][..], &stored[48..]].concat(), O).err(), Some(Error::Malformed));
    // damage, and inputs are wiped whatever happens
    let zeros = [&stored[..SK1], &[0; 47], &stored[TAIL - 1..]].concat();
    for (mut bad, error) in [
        (flipped(&stored, 0), Error::Malformed),
        (flipped(&stored, 47), Error::Malformed),
        (flipped(&stored, 48), Error::Malformed),
        (flipped(&stored, 79), Error::Malformed),
        (stored[1..].to_vec(), Error::Length),
        (stored[..TAIL].to_vec(), Error::Length),
        (vec![], Error::Length),
        ([&stored[..SK1], &[7; 48], &fitting(&[7; 48])].concat(), Error::Malformed),
        (zeros, Error::Malformed),
        (vec![0; 160], Error::Malformed),
        (vec![7; 160], Error::Malformed),
        (flipped(&stored, 80), Error::Malformed),
        (flipped(&stored, 127), Error::Malformed),
        (flipped(&stored, 128), Error::Malformed),
        (flipped(&stored, 159), Error::Malformed),
    ] {
        assert_eq!(load::<R>(R::IDS, &mut bad, O).err(), Some(error));
        assert!(bad.iter().all(|&b| b == 0));
    }
    let mut good = stored.clone();
    let (loaded, again) = load::<R>(R::IDS, &mut good, O).unwrap();
    assert!(
        good.iter().all(|&b| b == 0)
            && loaded.expose() == stored
            && again.to_bytes() == bytes
            && loaded.decapsulate(&ct, O).unwrap() == key
    );
    // parts of two keys, of one set or of two, do not load together, with either check value
    let (sk_b, pk_b) = SecretKey::<R>::generate(&hedge, &mut Listed::vector(R::IDS, 1), O).unwrap();
    let (sk_3, _) = SecretKey::<L3>::generate(&self::hedge(), &mut Listed::vector(L3::IDS, 0), O).unwrap();
    for check in [&stored[TAIL..], &sk_b.expose()[TAIL..]] {
        for mut spliced in
            [[&stored[..SK1], &sk_b.expose()[SK1..TAIL], check].concat(), [&sk_b.expose()[..SK1], &stored[SK1..TAIL], check].concat()]
        {
            assert_eq!(load::<R>(R::IDS, &mut spliced, O).err(), Some(Error::Malformed));
        }
    }
    for check in [&stored[TAIL..], &sk_3.expose()[TAIL..]] {
        let mut spliced = [&sk_3.expose()[..SK1], &stored[SK1..TAIL], check].concat();
        assert_eq!(load::<L3>(L3::IDS, &mut spliced, O).err(), Some(Error::Malformed));
    }
    // the consistency test of the LWE component sees a public key that does not belong to the secret key
    assert_eq!((sk.second.consistency_test(h, &pk.second), sk.second.consistency_test(h, &pk_b.second)), (Ok(()), Err(Error::Malformed)));
    // ShannonKEM's weight check (the first 4,096 bytes of y_0 cleared), the check of pk2 (all of y = 0, and one number 8191),
    // and each part cleared
    let light = |part: core::ops::Range<usize>, byte: u8| {
        let mut bytes = bytes.clone();
        bytes[part].fill(byte);
        PublicKey::<R>::from_bytes(R::IDS, &bytes).err()
    };
    let parts = [
        light(40..40 + 4096, 0),
        light(PK2 + SEED..bytes.len(), 0),
        light(PK2 + SEED..PK2 + SEED + 2, 0xff),
        light(0..PK2, 0),
        light(PK2..bytes.len(), 0),
    ];
    assert_eq!(parts, [Some(Error::Malformed); 5]);
    // the hedging key
    let (mut flat, mut fine) = ([5; 48], from_fn(|i| i as u8));
    assert_eq!(Hedge::<R>::new(&mut flat, O.memory).err(), Some(Error::Hedge));
    Hedge::<R>::new(&mut fine, O.memory).unwrap();
    assert!(flat == [0; 48] && fine == [0; 48]);
    // memory given back is taken again
    release_memory();
    assert!(sk.decapsulate(&ct, O).unwrap() == key);
    // no fallback to one component: a damaged loaded key of the LWE component is an error of the call
    sk.second.vectors[0] ^= 1;
    assert_eq!(sk.decapsulate(&ct, O).err(), Some(Error::Malformed));
}

#[test]
fn failing_source() {
    type R = L1;
    let hedge = hedge::<R>();
    for fail in 0..4 {
        let mut rng = Listed { fail, ..Listed::vector(R::IDS, 0) };
        assert_eq!(SecretKey::<R>::generate(&hedge, &mut rng, O).err(), Some(Error::Entropy));
        assert_eq!(rng.next, fail);
    }
    let mut rng = Listed::vector(R::IDS, 0);
    let (_, pk) = SecretKey::<R>::generate(&hedge, &mut rng, O).unwrap();
    for fail in 4..8 {
        (rng.next, rng.fail) = (4, fail);
        assert_eq!(pk.encapsulate(&hedge, &mut rng, O).err(), Some(Error::Entropy));
    }
    // On an error what was drawn is wiped, and nothing is written.
    let (h, mut work, mut out) = (How::untested(R::PLAN, O), [0xa5; combination::WORK], [0xa5; 48]);
    (rng.next, rng.fail) = (0, 1);
    assert_eq!(combination::seed(h, &[1; 48], &mut rng, &mut work, &mut out), Err(Error::Entropy));
    assert!(work == [0; combination::WORK] && out == [0xa5; 48]);
    rng.fail = usize::MAX;
    assert_eq!(combination::seed(h, &[1; 48], &mut rng, &mut work, &mut out), Ok(()));
    assert!(work == [0; combination::WORK] && out != [0xa5; 48]);
}

#[test]
fn comparison_of_keys() {
    let (sk, pk, ct, key, _) = vector::<L1>(0, O);
    let back = sk.decapsulate(&ct, O).unwrap();
    assert!(key == back && key.equals(back.expose()));
    for at in 0..32 {
        assert!(!key.equals(&flipped(back.expose(), at)));
    }
    assert!(!key.equals(&back.expose()[..31]) && !key.equals(&[]) && !key.equals(&[back.expose(), &[0]].concat()));
    assert_eq!(format!("{key:?} {sk:?} {pk:?} {:?}", hedge::<L1>()), "SharedKey(..) SecretKey(..) PublicKey(..) Hedge(..)");
}
/// Two equal differences must not cancel, and the order of the strings must not count.
#[test]
fn comparison_sees_every_pattern() {
    let a: Vec<u8> = (0..48).collect();
    assert_eq!(differ(&a, &a), 0);
    for (i, j) in (0..48 * 48).map(|n| (n / 48, n % 48)) {
        for bit in [1, 0x80] {
            let mut b = a.clone();
            b[i] ^= bit;
            b[j] ^= bit;
            assert_eq!((differ(&a, &b) != 0, differ(&b, &a) != 0), (i != j, i != j));
        }
    }
}
/// A stored key that is too long is refused like one that is too short, and wiped.
#[test]
fn long_stored_key() {
    let mut long = vec![3; SECRET_KEY_BYTES + 1];
    assert_eq!(load::<L1>(L1::IDS, &mut long, O).err(), Some(Error::Length));
    assert!(long.iter().all(|&b| b == 0));
}
