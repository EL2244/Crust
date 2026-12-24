//! Berlekamp-Welch decoding with errors and erasures, in a fixed sequence of steps (SPEC section 6).
use crate::{mask_eq, mask_less, select, Field, Params};

/// Entry x stands for P(x), and is kept if it is below M. Gives a polynomial and a mask. The mask is all ones if, among
/// the kept entries, (correct) - (incorrect) >= K for that polynomial.
pub fn decode(p: &Params, entries: &[u32]) -> (Vec<u32>, u32) {
    let kept: Vec<u32> = entries.iter().map(|&v| mask_less(v, p.m)).collect();
    let value: Vec<u32> = entries.iter().zip(&kept).map(|(v, mask)| v & mask).collect();
    let (f, m) = (Field::new(p.m), value.len());
    // Each of a and b is a pair (N, E), laid end to end, with N(x) = value(x) E(x) at the kept points so far.
    let half = m + p.coefficients + 1;
    let (mut a, mut b) = (vec![0; 2 * half], vec![0; 2 * half]);
    (a[0], b[half]) = (1, 1);
    let (mut degree_a, mut degree_b) = (0, p.coefficients as u32 - 1);
    for x in 0..m as u32 {
        let miss = |g: &[u32]| {
            f.reduce(f.evaluate(&g[..half], x) + (p.m - value[x as usize]) * f.evaluate(&g[half..], x))
                & kept[x as usize]
        };
        let (miss_a, miss_b) = (miss(&a), miss(&b));
        // Of the pairs that miss, the lower is multiplied by (X - x); the other has its miss canceled.
        let raise_a = !mask_eq(miss_a, 0) & (mask_eq(miss_b, 0) | !mask_less(degree_b, degree_a));
        let raise_b = !mask_eq(miss_b, 0) & !raise_a;
        let mut previous = 0;
        for (a, b) in a.iter_mut().zip(&mut b) {
            let pivot = select(raise_a, *a, *b);
            let (raised, canceled) =
                (f.reduce(previous + (p.m - x) * pivot), f.reduce(miss_a * *b + (p.m - miss_b) * *a));
            *a = select(raise_a, raised, select(raise_b, canceled, *a));
            *b = select(raise_b, raised, select(raise_a, canceled, *b));
            previous = pivot;
        }
        (degree_a, degree_b) = (degree_a + (raise_a & 1), degree_b + (raise_b & 1));
    }

    // The polynomial is N / E for the pair b. Divide as power series, after removing a common factor X.
    let shift = mask_eq(b[half], 0);
    let at = |i: usize| select(shift, b[i + 1], b[i]);
    let (scale, mut secret) = (f.inverse(at(half)), Vec::<u32>::new());
    for i in 0..p.coefficients {
        secret.push(f.reduce(scale * (0..i).fold(at(i), |r, d| f.reduce(r + (p.m - secret[d]) * at(half + i - d)))));
    }
    let (mut correct, mut incorrect) = (0, 0);
    for x in 0..m {
        let agrees = mask_eq(f.evaluate(&secret, x as u32), value[x]);
        (correct, incorrect) = (correct + (kept[x] & agrees & 1), incorrect + (kept[x] & !agrees & 1));
    }
    (secret, !mask_less(correct, incorrect + p.coefficients as u32))
}
