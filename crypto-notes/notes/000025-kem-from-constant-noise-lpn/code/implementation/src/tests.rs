use crate::code::rule::{leading, ranks_in, ranks_of, splits};
use crate::code::{Code, InnerCode};
use crate::compress::band::Band;
use crate::kem::{self, CT_HEADER};
use crate::oblivious::fetch;
use crate::params::Params;
use crate::shake::{digest, shake256};
use std::array::from_fn;
use std::cmp::Reverse;
use std::simd::prelude::*;

fn hex_digest(input: &[u8]) -> String {
    digest(input).iter().flat_map(|word| word.to_le_bytes()).map(|b| format!("{b:02x}")).collect()
}

/// Pseudorandom words for the tests.
fn words(seed: u64) -> impl Iterator<Item = u64> {
    (0..).flat_map(move |i| shake256::<17>(&[seed, i]))
}

// ---- The KEM

/// Runs the session of the paper's test vector, and compares the digests of pk, ct and K.
fn check_vector(params: &Params, expected: [&str; 3]) {
    let [sk, fresh] = [8, 9].map(|d| shake256(&[1, 0, 0, 0, d, 0]));
    let recipient = kem::generate(params, &sk);
    let (ct, key) = kem::encapsulate(params, &recipient.pk, &fresh).unwrap();
    let key_bytes = key.map(u64::to_le_bytes).concat();
    assert_eq!([&recipient.pk, &ct, &key_bytes].map(|bytes| hex_digest(bytes)), expected);
    assert_eq!(kem::decapsulate(params, &recipient, &ct), Some(key));
}

#[test]
#[ignore = "full size"]
fn test_vector() {
    let expected = [
        "0963c1520ffd4f598d770dfae2469fa19db32df9a94fc746cd779d5837fdf078",
        "cadb1e769602526ab41b32f43fd032d474c4b8227f9a1efd6c39cbe8872101f9",
        "362991d7f3e13e357b70fbeb840172aa961f7502a8818e9d160d7b0a8850b8ef",
    ];
    check_vector(&Params::full(), expected);
}

#[test]
fn toy_vector() {
    let expected = [
        "63dca2a26de507e80011aeda4d6a21850aa3970bb7e0a6b2c3f50c47cb6ac34a",
        "d049df5d96cc8b3a0b012bbb039d6d2e3c29ddc3ccef2a45f790270e784170de",
        "18815796328017c31522525b44bc1d453d1068fbc8e19d5e5fc9875e8247051d",
    ];
    check_vector(&Params::toy(), expected);
}

#[test]
fn sizes() {
    let params = Params::full();
    assert_eq!(kem::public_key_len(&params), 10_450_984);
    assert_eq!(kem::ciphertext_len(&params), 7_718_836);
}

#[test]
fn malformed_inputs_are_rejected() {
    let params = Params::toy();
    let recipient = kem::generate(&params, &[1; 8]);
    let (ct, key) = kem::encapsulate(&params, &recipient.pk, &[5; 8]).unwrap();
    assert_eq!(kem::decapsulate(&params, &recipient, &ct), Some(key));

    // One bit of the salt, tau, sigma, the rest of r0, r1, and each end of the matrix.
    for byte in [0, 32, 80, 127, 128, CT_HEADER, ct.len() - 1] {
        let mut altered = ct.clone();
        altered[byte] ^= 1;
        assert_eq!(kem::decapsulate(&params, &recipient, &altered), None);
    }
    assert_eq!(kem::decapsulate(&params, &recipient, &ct[1..]), None);
    assert_eq!(kem::decapsulate(&params, &kem::generate(&params, &[2; 8]), &ct), None);

    let mut other_label = recipient.pk.clone();
    other_label[0] ^= 1;
    assert!(kem::encapsulate(&params, &other_label, &[5; 8]).is_none());
    assert!(kem::encapsulate(&params, &recipient.pk[..1000], &[5; 8]).is_none());
}

#[test]
fn fetch_reads_the_right_entries() {
    let table: Vec<u64> = words(0).take(800).collect();
    let indices: Vec<u64> =
        [0, 799, 799].into_iter().chain(words(1).map(|x| x % 800)).take(400).collect();
    let vectors: Vec<u64x8> = indices.chunks(8).map(u64x8::from_slice).collect();
    let fetched = fetch(&table, &vectors);
    for (i, &index) in indices.iter().enumerate() {
        assert_eq!(fetched[i / 8][i % 8], table[index as usize]);
    }
}

// ---- The compression

#[test]
fn expansion_is_the_matrix_plus_noise() {
    let tree = Params::toy().tree;
    let z: Vec<u64> = words(0).take(8192).collect();
    let (mut noise, mut y) = (z.clone(), vec![0; tree.compressed_len]);
    assert!(!tree.compress(&[1; 4], &[2; 8], &mut noise, &mut y));
    let sum: Vec<u64> = z.iter().zip(&noise).map(|(z, e)| z ^ e).collect();
    assert_eq!(tree.expand(&[1; 4], &y), sum);

    // The mean is 32768 and the standard deviation 175.
    let ones: u32 = noise.iter().map(|word| word.count_ones()).sum();
    assert!(ones.abs_diff(32768) < 700);
}

/// The real tree never aborts in practice, so this tries bands that are close to full.
#[test]
fn dependent_rows_are_detected() {
    let beta: Vec<u8> = words(0).take(200).flat_map(u64::to_le_bytes).collect();
    // The first band is one long run, and the second has many short ones.
    for slope in [0, 1 << 16] {
        let band = Band { beta: &beta, slope, rows: 1024 };
        let mut outcomes = [0; 2];
        for trial in 0..40 {
            let mut random = words(trial + 1);
            let mut forced = [0u64; 16];
            let count = band.columns() as u32 - 8 + trial as u32 % 10;
            while forced.iter().map(|word| word.count_ones()).sum::<u32>() < count {
                let row = random.next().unwrap() % 1024;
                forced[row as usize / 64] |= 1 << (row % 64);
            }
            let [targets, free_bits]: [[u64; 16]; 2] =
                from_fn(|_| from_fn(|_| random.next().unwrap()));
            let forced_part = |z: &[u8], mut word: [u64; 16]| -> [u64; 16] {
                band.add_product(z, &mut word);
                from_fn(|j| word[j] & forced[j])
            };

            // The rank of the forced rows, by plain elimination on the columns.
            let mut basis: Vec<[u64; 16]> = Vec::new();
            for c in 0..band.columns() {
                let mut unit = vec![0; band.columns() / 8];
                unit[c / 8] = 1 << (c % 8);
                let reduce = |v: [u64; 16], b: &[u64; 16]| v.min(from_fn(|j| v[j] ^ b[j]));
                let column = basis.iter().fold(forced_part(&unit, [0; 16]), reduce);
                if column != [0; 16] {
                    basis.push(column);
                }
            }

            let mut z = vec![0; band.columns() / 8];
            let dependent = band.solve(&forced, &targets, &free_bits, &mut z) != 0;
            assert_eq!(dependent, basis.len() < count as usize);
            assert!(dependent || forced_part(&z, targets) == [0; 16]);
            outcomes[dependent as usize] += 1;
        }
        assert!(outcomes[0] > 0 && outcomes[1] > 0);
    }
}

// ---- The decoder

#[test]
fn number_of_candidates() {
    let code = Params::full().code;
    let mut total = 0;
    for (chosen, _) in splits() {
        for classes in code.global_triples() {
            let completions = code.completions(&classes[leading(chosen, classes)..]);
            let pairs =
                completions.iter().enumerate().map(|(c4, &n)| ranks_of(c4).len() * ranks_in(n));
            let triples: usize = classes.iter().map(|&class| ranks_of(class).len()).product();
            total += 3 * triples * pairs.sum::<usize>();
        }
    }
    assert_eq!(total, 737_568);
}

/// The symbols of one block in the order of each rank, computed as the paper defines them.
struct PlainLists {
    first_level: i32,
    global: Vec<u32>,
    coset: Vec<Vec<u32>>,
    deep: Vec<Vec<u32>>,
}

fn plain_lists(code: &Code, vectors: &[u32], rows: &[u64]) -> PlainLists {
    let bits = code.high_bits + code.low_bits;
    let mut scores = vec![0i32; 1 << bits];
    for (i, &vector) in vectors.iter().enumerate() {
        scores[vector as usize] += 1 - 2 * (rows[i / 64] >> (i % 64) & 1) as i32;
    }
    for step in (0..bits).map(|bit| 1 << bit) {
        for v in (0..1 << bits).filter(|v| v & step == 0) {
            (scores[v], scores[v + step]) =
                (scores[v] + scores[v + step], scores[v] - scores[v + step]);
        }
    }
    let level = |v: u32| {
        let reduced = (code.scale as i32 * scores[v as usize] + 24576).rem_euclid(1 << 16) - 24576;
        reduced.div_euclid(16).clamp(0, 1023)
    };
    let mut symbols: Vec<u32> = (0..1 << bits).collect();
    symbols.sort_by_cached_key(|&v| Reverse((level(v), v)));

    let empty = vec![Vec::new(); 1 << code.high_bits];
    let mut lists = PlainLists {
        first_level: level(symbols[0]),
        global: vec![],
        coset: empty.clone(),
        deep: empty,
    };
    let mut seen_in_cell = vec![0; 1 << bits];
    for v in symbols {
        let (coset, cell) = (code.high(v) as usize, v as usize & !(63 << (code.low_bits - 6)));
        lists.deep[coset].push(v);
        seen_in_cell[cell] += 1;
        if seen_in_cell[cell] <= 4 {
            lists.coset[coset].push(v);
            if lists.coset[coset].len() <= 64 {
                lists.global.push(v);
            }
        }
    }
    lists
}

fn plain_candidates(code: &Code, inner_code: &InnerCode, rows: &[u64]) -> Vec<[u32; 6]> {
    let len = rows.len() / 6;
    let lists: [_; 6] = from_fn(|g| plain_lists(code, &inner_code.0[g], &rows[g * len..]));
    let mut by_place = [0, 1, 2, 3, 4, 5];
    by_place.sort_by_key(|&g| Reverse(lists[g].first_level));
    let pairs =
        |c: usize, d: usize| ranks_of(c).flat_map(move |i| ranks_of(d).map(move |j| (i, j)));

    let mut candidates = Vec::new();
    for (chosen, others) in splits() {
        let (first, rest) = (chosen.map(|p| by_place[p]), others.map(|p| by_place[p]));
        for c in code.global_triples() {
            let a = leading(chosen, c);
            if !code.admissible(&c[a..], 0, 0) {
                continue;
            }
            let n = if a == 3 { code.deep_classes } else { code.coset_classes };
            let admissible = (0..n * n).filter(|i| code.admissible(&c[a..], i / n, i % n));
            for (r4, r5) in admissible.flat_map(|i| pairs(i / n, i % n)) {
                for ranks in
                    pairs(c[0], c[1]).flat_map(|(i, j)| ranks_of(c[2]).map(move |k| [i, j, k]))
                {
                    let symbols: [u32; 3] = from_fn(|i| lists[first[i]].global[ranks[i]]);
                    let highs = symbols.map(|v| code.high(v));
                    let coset =
                        |g: usize| code.interpolate(first.map(|g| g as u32), highs, g as u32);
                    for turn in 0..3 {
                        let [g4, g5, g6] = from_fn(|i| rest[(i + turn) % 3]);
                        let mut m = [0; 6];
                        (0..3).for_each(|i| m[first[i]] = symbols[i]);
                        for (g, rank) in [(g4, r4), (g5, r5)] {
                            let kind = if a == 3 { &lists[g].deep } else { &lists[g].coset };
                            m[g] = kind[coset(g) as usize][rank];
                        }
                        m[g6] =
                            code.symbol(coset(g6), code.low(m.iter().fold(0, |sum, v| sum ^ v)));
                        candidates.push(m);
                    }
                }
            }
        }
    }
    candidates
}

/// A session needs only the first candidate, almost always. The failure bound needs all of them.
#[test]
fn decoder_lists_the_candidates_of_the_definition() {
    let params = Params::toy();
    for trial in 0..6 {
        let mut random = words(trial);
        let mut next = || random.next().unwrap();
        let inner_code = InnerCode::derive(&params.code, params.sets_per_block, &[trial; 6]);
        // Noise rates of 1/2, 7/16 and 1/8. At the last, the scores of the message wrap around.
        let mut noise = || match trial % 3 {
            0 => next(),
            1 => next() & (next() | next() | next()),
            _ => next() & next() & next(),
        };
        let mut rows: Vec<u64> = (0..params.sets()).map(|_| noise()).collect();
        inner_code.add_codeword(params.code.message(from_fn(|_| next() as u32)), &mut rows);

        let mut found: Vec<[u32; 6]> = Vec::new();
        params.code.decode(&inner_code, &rows, &mut |m| found.push(from_fn(|g| m[g])));
        let mut expected = plain_candidates(&params.code, &inner_code, &rows);
        found.sort();
        expected.sort();
        assert_eq!(found.len(), 80_748);
        assert!(found == expected, "trial {trial}");
    }
}
