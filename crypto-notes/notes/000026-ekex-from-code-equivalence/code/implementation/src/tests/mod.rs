use crate::scheme::{chart::Chart, code::*, coins::Stream, field::Field, keccak::*, run::Party};
use crate::*;
use std::io::Write;

fn text(file: &str) -> String {
    std::fs::read_to_string(format!("{}/params/test/{file}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}
fn hex(x: &[u8]) -> String {
    x.iter().map(|b| format!("{b:02x}")).collect()
}
/// Changes the byte at a given position of the stream by xor, or ends the stream there if the change is 0.
struct Tamper<W>(W, u64, u8);
impl<W: Write> Write for Tamper<W> {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        let mut b = b.to_vec();
        if let Some(x) = b.get_mut(self.1 as usize) {
            *x ^= self.2;
            if self.2 == 0 {
                return Err(std::io::ErrorKind::BrokenPipe.into());
            }
        }
        self.1 = self.1.wrapping_sub(b.len() as u64);
        self.0.write_all(&b).map(|_| b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.0.flush()
    }
}
type Outcome = (Result<String, Error>, Report);
fn pair(par: [&Params; 2], v: u8, tamper: [(u64, u8); 2]) -> [Outcome; 2] {
    let ((r0, w0), (r1, w1)) = (std::io::pipe().unwrap(), std::io::pipe().unwrap());
    let patience = std::time::Duration::from_secs(if tamper == [CLEAN; 2] { 600 } else { 2 });
    let play = |role: Role, r, w| {
        let (keys, report) = exchange(
            role,
            par[role as usize],
            &mut KnownAnswer(role, v),
            r,
            Tamper(w, tamper[role as usize].0, tamper[role as usize].1),
            Timing { patience, paced: false },
        );
        (keys.map(|k| [k.aead(Role::Initiator), k.aead(Role::Responder)].map(hex).join(" ")), report)
    };
    std::thread::scope(|s| {
        let other = s.spawn(|| play(Role::Responder, r0, w1));
        [play(Role::Initiator, r1, w0), other.join().unwrap()]
    })
}
const CLEAN: (u64, u8) = (u64::MAX, 0);
fn vectors(wanted: impl Fn(&str) -> bool) {
    assert!(include_str!("KAT.txt").lines().any(&wanted));
    for line in include_str!("KAT.txt").lines().filter(|l| wanted(l)) {
        let w: Vec<&str> = line.split(' ').collect();
        let par = Params::parse(&text(w[0])).unwrap();
        for (keys, r) in pair([&par; 2], w[1].parse().unwrap(), [CLEAN; 2]) {
            let got = format!(
                "{} {} {} {} {} {} {}",
                r.runs,
                r.batches,
                r.bytes[0],
                r.bytes[1],
                hex(&r.digests[0]),
                hex(&r.digests[1]),
                keys.unwrap_or("no key".into())
            );
            assert_eq!(got, w[2..].join(" "));
        }
    }
}
#[test]
fn toy_vectors() {
    vectors(|l| l.starts_with("toy"))
}
/// All 121 rounds of eKEX and all kinds of steps, on short codes.
#[test]
fn vector_on_short_codes() {
    vectors(|l| l.starts_with("short-codes"))
}
#[test]
fn vector_for_the_middle_rounds() {
    vectors(|l| l.starts_with("middle-rounds"))
}
/// Four whole runs of eKEX. A few minutes of processor time.
#[test]
#[ignore]
fn vector_at_full_size() {
    vectors(|l| l.starts_with("four-runs"))
}
/// If several strings have the tag, the first is taken.
#[test]
fn the_search_takes_the_first_match() {
    let (input, bits): ([u64; 17], Vec<usize>) = (core::array::from_fn(|i| i as u64), (400..430).collect());
    assert_eq!(search(&input, &bits, 2, &[]).0, Some(key_hash(&input)));
    // A position that is listed twice gives each string many times.
    let mut other = input;
    other[7] ^= 1;
    assert_eq!(search(&other, &[448; 20], 3, &key_hash(&input)[..4]).0, Some(key_hash(&input)));
}
/// The range and the sizes that the paper asks of the parameters and of a program.
#[test]
fn the_parameters_lie_in_the_range() {
    let set = text("../eKEX-321.txt");
    let par = Params::parse(&set).unwrap();
    let (m, gap) = (par.shape.len(), |(n, k): (usize, usize)| n.abs_diff(2 * k));
    assert!(par.is_ekex() && par.f.p == 37 && par.f.io == 6 && par.group == 42 && m == 121 && par.pack == [8, 22, 43] && par.spare >= 32);
    assert_eq!([par.runs, par.floor, par.cap, par.flips, par.batches as usize], [608, 269, 379, 4, 8]);
    assert!(gap(par.shape[0]) >= 402 && gap(par.shape[m - 1]) >= 400 && par.shape[0].0 < 1 << 13);
    assert!(par.samples <= 1 << 19 && par.weight[0] + par.weight[1] <= 1680);
    assert_eq!(par.step.iter().map(|e| 4 + e.s + e.y).max(), Some(75));
    for t in 1..m {
        let (e, n) = (par.step[t], par.shape[t].0 + par.step[t].y);
        // Bob's and Alice's eliminations: marked and masked coordinates, and the hull before anything is removed.
        for (marked, n, h) in [(4 + e.s + e.y, n, par.chart(t).d + e.y), (4 + e.c, par.reply_chart(t).n, par.reply_chart(t).d)] {
            assert!((1460..=10500).contains(&n) && 48 + 2 * marked <= h && 1000 * h <= 528 * (n - marked) && h >= 210);
        }
        // Sums in the products stay exact.
        assert!(n * 36 * 36 < 1 << 24);
    }
    for (a, b) in [("pack 8 2", "pack 8 1"), ("608 269", "608 268"), ("379 4 8", "379 4 6")] {
        assert!(!Params::parse(&set.replace(a, b)).unwrap().is_ekex());
    }
}
/// The key hash and the streams against the plain sponge, and a search for flips at both ends of the string.
#[test]
fn streams_and_key_hash() {
    let mut bytes: Vec<u8> = (0..136).map(|i| (i * i + 3) as u8).collect();
    let first = xof::<136>(4, &[&[7, 2, 1, 4, 3, 0, 0], &bytes[..64], &9u64.to_le_bytes()]);
    let mut coins = Stream::new(&bytes[..64], 7, 0x102, 0x304);
    (0..17).for_each(|_| _ = coins.take(64));
    assert!(first.chunks(8).all(|w| coins.take(64)[8..16] == *w));
    bytes[..8].copy_from_slice(&[8, 5, 1, 0, 0, 0, 0, 0]);
    bytes[135] = 0x9f;
    let words = |x: &[u8]| -> [u64; 17] { core::array::from_fn(|i| u64::from_le_bytes(x.as_chunks().0[i])) };
    let (input, bits) = (words(&bytes), [320, 500, 777, 900, 1000, 1077, 1078, 779, 1079]);
    let hash = key_hash(&input);
    assert_eq!(hash, words(&xof::<136>(8, &[&bytes[1..135]])));
    for set in [0u32, 1, 256, 257, 0x61, 0x1e0, 0x10f] {
        let mut other = input;
        bits.iter().enumerate().for_each(|(i, at)| other[at / 64] ^= (set as u64 >> i & 1) << (at % 64));
        assert_eq!(search(&other, &bits, 4, &hash[..4]).0, (set.count_ones() <= 4).then_some(hash));
    }
    // Every word of the tag counts.
    for j in 0..4 {
        let mut tag = hash;
        tag[j] ^= 1 << 63;
        assert_eq!(search(&input, &bits, 1, &tag[..4]).0, None);
    }
}
#[test]
fn shake_and_digest() {
    assert_eq!(hex(&xof::<16>(b'a', &[b"bc"])), "483366601360a8771c6863080cc4114d");
    let data: Vec<u8> = (0..200_000u32).map(|i| (i * i >> 7) as u8).collect();
    let (mut whole, mut parts) = (Digest::new(), Digest::new());
    whole.take(&data);
    data.chunks(977).for_each(|c| parts.take(c));
    let leaves: Vec<u8> = data.chunks(8144).zip(0u64..).flat_map(|(c, i)| xof::<64>(5, &[&i.to_le_bytes()[..7], c])).collect();
    assert!(whole.value() == parts.value() && whole.value() == xof(6, &[&leaves, &200_000u64.to_le_bytes()]));
}
#[test]
fn field() {
    for p in [5, 13, 17, 29, 37, 41, 53, 61] {
        let f = Field::new(p);
        assert!(
            (0..=u16::MAX).all(|x| f.reduce16(x) == x % p as u16) && (0..1 << 26).step_by(7).all(|x| f.reduce(x) as u32 == x % p as u32)
        );
        assert!((1..p).all(|x| f.mul(x, f.inverse(x)) == 1 && f.add(x, f.neg(x)) == 0) && f.neg(0) == 0);
    }
}
#[test]
fn masks_are_uniform() {
    let (mut coins, mut seen) = (Stream::new(&[7; 64], 5, 0, 0), std::collections::HashMap::new());
    (0..384_000).for_each(|_| *seen.entry(coins.mask(4).unwrap()).or_insert(0i64) += 1);
    let chi: i64 = seen.values().map(|x| (x - 1000) * (x - 1000)).sum::<i64>() / 1000;
    assert!(seen.len() == 384 && (280..500).contains(&chi), "{chi}");
}
#[test]
fn no_run_is_kept_at_threshold_zero() {
    let par = Params::parse(&text("toy1.txt").replace("110 580", "110 0")).unwrap();
    assert!(pair([&par; 2], 0, [CLEAN; 2]).iter().all(|(keys, r)| *keys == Err(Error::Batches) && r.batches == 5 && r.kept == 0));
}
/// All runs discarded or all kept, as seen by both parties or by one.
#[test]
fn floor_and_cap_hold_on_both_sides() {
    let with = |force| Params { force, ..Params::parse(&text("toy1.txt")).unwrap() };
    for force in [Some(0), Some(1)] {
        assert!(pair([&with(force); 2], 0, [CLEAN; 2])
            .iter()
            .all(|(keys, r)| *keys == Err(Error::Batches) && r.batches == 5 && r.calls == 0));
        for one in [[&with(force), &with(None)], [&with(None), &with(force)]] {
            assert!(pair(one, 0, [CLEAN, (u64::MAX, 1)]).iter().all(|o| o.0.is_err()));
        }
    }
}
#[test]
fn a_stuck_source_is_refused() {
    assert!(entropy::distinct(&[1, 2, 3]) && !entropy::distinct(&[1, 2, 1]) && SystemEntropy.draw(&mut [0; 64]).is_ok());
}
#[test]
fn rows() {
    for p in ["5", "13", "17", "29", "37", "41", "53", "61"] {
        let par = Params::parse(&text("toy1.txt").replace("prime 29", &format!("prime {p}"))).unwrap();
        let (mut coins, mut back) = (Stream::new(&[1; 64], 0, 0, 0), [0; 320]);
        for l in (1..300).cycle().take(9000) {
            let (mut x, mut bytes) = (vec![0; l], vec![]);
            coins.symbols(par.f, &mut x).unwrap();
            x[l / 3..l / 2].fill(par.f.p - 1);
            put_row(&par, &x, &mut bytes);
            assert!(get_row(&par, &bytes, &mut back, l).unwrap().is_empty() && back[..l] == x);
            // Every other byte string is refused or is the encoding of what it decodes to.
            let (at, mut again) = (coins.word() as usize % bytes.len(), vec![]);
            bytes[at] |= coins.word() as u8;
            if get_row(&par, &bytes, &mut back, l).is_ok() {
                put_row(&par, &back[..l], &mut again);
                assert!(again == bytes && back[..l].iter().all(|x| *x < par.f.p));
            }
        }
    }
}
#[test]
fn different_parameters_give_no_key() {
    let [a, b] = [text("toy1.txt"), text("toy1.txt").replace("pack 3 2 5", "pack 3 2 6")].map(|x| Params::parse(&x).unwrap());
    assert!(pair([&a, &b], 0, [CLEAN; 2]).iter().all(|o| o.0 == Err(Error::Hello)));
}
#[test]
fn a_verdict_over_one_is_malformed() {
    let par = Params::parse(&text("toy1.txt")).unwrap();
    let bytes = pair([&par; 2], 1, [CLEAN; 2])[0].1.bytes;
    assert_eq!(pair([&par; 2], 1, [CLEAN, (bytes[1] - 66, 2)])[0].0, Err(Error::Malformed));
}
/// A changed byte or a cut line never gives different keys, and a cut line gives no key.
#[test]
fn damage_gives_no_wrong_key() {
    let par = Params::parse(&text("toy1.txt").replace("48 16 36", "8 1 8").replace("pack 3 2 5", "pack 1 0 2")).unwrap();
    let bytes = pair([&par; 2], 1, [CLEAN; 2])[0].1.bytes;
    for side in 0..2 {
        for (at, change) in
            (0..16).flat_map(|i| [(i * i * 301, 0), (i * i * 301, 0xf8), (bytes[side] - 1 - 2 * i, 0), (bytes[side] - 1 - 2 * i, 1)])
        {
            let mut tamper = [CLEAN; 2];
            tamper[side] = (at, change);
            let [i, r] = pair([&par; 2], 1, tamper).map(|o| o.0);
            assert!(i.is_err() || r.is_err() || i == r && (change != 0 || at >= bytes[side]), "{side} {at} {change} {i:?} {r:?}");
        }
    }
}
/// The matrix work of a party is the same number for every seed, so for every value of bits and masks.
#[test]
fn work_does_not_depend_on_secrets() {
    for file in ["toy1.txt", "toy4.txt"] {
        let par = Params::parse(&text(file)).unwrap();
        let mut seen: Vec<u64> = (0..8).flat_map(|v| pair([&par; 2], v, [CLEAN; 2])).map(|o| o.1.products / o.1.batches as u64).collect();
        seen.dedup();
        assert_eq!(seen.len(), 1, "{seen:?}");
    }
}
/// The messages do not depend on the extra rows; too few of them give a visible failure and never other bytes.
#[test]
fn extra_rows_change_no_byte() {
    for (file, v) in ["toy3.txt", "toy4.txt"].iter().flat_map(|f| [(f, 0), (f, 1)]) {
        let with = |spare| pair([&Params { spare, ..Params::parse(&text(file)).unwrap() }; 2], v, [CLEAN; 2]);
        let all = with(48);
        for (spare, o) in [1, 2, 4].iter().flat_map(|s| with(*s).map(|o| (*s, o))) {
            let stopped = [Err(Error::Window), Err(Error::Peer(4)), Err(Error::Channel)].contains(&o.0);
            assert!(if stopped { spare < 4 } else { spare > 1 && o.0 == all[0].0 && o.1.digests == all[0].1.digests }, "{file} {spare}");
        }
    }
}
/// A code with a zero column to clear, two equal ones, or too few pivots has no chart.
#[test]
fn missing_charts_are_flagged() {
    let (f, mut coins, s) = (Field::new(29), Stream::new(&[3; 64], 0, 0, 0), Chart::new((700, 320), false));
    for case in 0..5 {
        let (mut work, mut spare) = (Work::default(), sys::Mat::exact(48, 330));
        work.a[5].shape(710, 331);
        (0..710).for_each(|i| coins.symbols(f, &mut work.a[5].row_mut(i)[..331]).unwrap());
        (0..48).for_each(|i| coins.symbols(f, &mut spare.row_mut(i)[..330]).unwrap());
        [0..0, 0..24, 0..25, 698..700, 700..702][case].clone().for_each(|i| work.a[5].row_mut(i).fill(case as u8 / 4));
        let (mut note, mut body) = (vec![0; s.at(25)], vec![0; s.body]);
        let done = work.chart(f, s, (&spare, 48), [&range(0, 700), &[], &range(700, 710)], 4, &mut note, &mut body);
        assert!(done.err() == (case > 1).then_some(Error::Window) && (case != 1 || note[..48] == [[0; 24], [255; 24]].concat()), "{case}");
    }
}
#[test]
fn bits_are_uniform_in_their_window() {
    let par = Params::parse(&text("toy3.txt")).unwrap();
    let mut seen = [0i64; 16];
    for i in 0..28_000u32 {
        let party = Party::new(&par, [i.to_le_bytes(); 16].concat());
        let mut runs: Vec<_> = (0..4).map(|j| party.setup(j, false).unwrap()).collect();
        party.bits(1, &mut runs).unwrap();
        seen[runs.iter().fold(0, |s, r| 2 * s + r.bit as usize)] += 1;
    }
    assert!(seen[0] + seen[15] == 0 && seen[1..15].iter().map(|x| (x - 2000) * (x - 2000)).sum::<i64>() < 40 * 2000, "{seen:?}");
}
/// The bytes of a session with one batch.
#[test]
fn a_session_has_its_size() {
    let par = Params::parse(&text("../eKEX-321.txt")).unwrap();
    let both = |t, j| 2 + par.commitment_bytes(t, j) + if t > 0 { par.reply_bytes(t) } else { par.pair_bytes() };
    let codes: usize = (0..par.shape.len()).flat_map(|t| (0..par.runs).map(move |r| both(t, r / 2))).sum();
    let blocks: usize = (0..par.samples).step_by(64).map(|i| 1 + par.block_bytes(64.min(par.samples - i))).sum();
    assert_eq!(codes + par.runs * blocks, 319_710_741_978);
    // Hello, verdicts, salt and tag, confirmation.
    assert_eq!(2 * 69 + (par.runs + 2) + 65 + 34, 847);
}
#[test]
fn bad_files_are_refused() {
    for (a, b) in [
        ("lock 34", "lock 33"),
        ("cell 121", "cell 122"),
        ("115 0 17", "115 0 39"),
        (" 17", " 9"),
        ("prime 29", "prime 31"),
        ("prime 29", ""),
        ("36 4", "36 5"),
        (" 48", " 50"),
        ("3 2 5", "3 2"),
        ("3 2 5", "3 2 25"),
        ("3 2 5", "3 10 5"),
    ] {
        assert!(Params::parse(&text("toy1.txt").replace(a, b)).is_err(), "{b}");
    }
}
