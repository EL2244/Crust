//! The linear algebra of KeyGen, Enc and Decaps. CONSTANT-TIME.md describes the method.
//! A code with its functional is held as the matrix (T t; t 0). It maps (x, 0) to (xT, x.t); (x, 1) gives the coset of theta = (0, t).
use crate::field::{choose, same, zero, Field};
use crate::matrix::{pick, unit, Mat, Order, NONE};
use crate::params::Params;
use crate::wire::{bits, split, write};

/// In the encoding of Delta only this many coordinate pairs, the last ones, may be exchanged.
const MARKS: usize = 69;
/// The number of rows that receive random combinations of later rows, since the signed permutation can make a column sparse.
pub const MIX: usize = 64;
const ALL: (usize, usize) = (0, 0);

/// Completes a matrix that has one of the entries (i, j), (j, i): skew-symmetric on the first n indices, symmetric elsewhere.
pub fn mirror(f: Field, mut u: Mat, n: usize) -> Mat {
    let t = u.t();
    for i in 0..u.r {
        let (d, n) = (u[i][i], n * (i < n) as usize);
        u[i].iter_mut().zip([&f.negs(&t[i][..n]), &t[i][n..]].concat()).for_each(|(x, y)| *x |= y);
        u[i][i] = d
    }
    u
}
fn upper(m: &Mat, n: usize, at: usize, off: usize) -> Vec<u8> {
    (0..n).map(|i| &m[i][at + i + off..at + n]).collect::<Vec<_>>().concat()
}
fn full(piv: &[u16]) -> u8 {
    piv.iter().fold(255, |s, p| s & !zero((p ^ NONE) as usize))
}
/// Replaces (X_i, Z_i) by (signs[0] * Z_i, signs[1] * X_i) for each i whose mask is set.
pub fn turn(f: Field, a: &mut Mat, marks: &[u8], signs: [u8; 2]) {
    let g = marks.len();
    for i in 0..a.r {
        let other = [f.times(signs[0], &a[i][g..2 * g]), f.times(signs[1], &a[i][..g])].concat();
        a[i].iter_mut().zip(other).zip(marks.iter().chain(marks)).for_each(|((x, y), m)| *x ^= (*x ^ y) & m)
    }
}
fn less(a: usize, b: usize) -> u8 {
    !zero(a.wrapping_sub(b) >> 63)
}
/// Appends (C_1, t_1), z_rej and Delta, or aborts. `coins` holds z_rej, the signs and the order; `own` affects only whether it aborts.
pub fn keygen(par: &Params, t: Mat, coins: &[u8], own: &[u8], out: &mut Vec<u8>) -> Option<()> {
    let (f, [h, w, g, k, r]) = (par.f, par.sizes());
    // Row s holds the entries of the basis of C_0 at position s, followed by 1 and s, which record the sign and the origin of the row.
    let a = Mat::of(2 * h, r + 3, |s| {
        let [a, b] = [[1, f.p - f.half], [f.al, f.mul(f.al, f.half)]][s % 2];
        let mut y = f.times(b, &t[s / 2]);
        (y[s / 2], y[r]) = (a, 1);
        [choose(zero((coins[64 + s / 8] >> (s % 8) & 1) as usize), &y, &f.negs(&y)), (s as u16).to_le_bytes().to_vec()].concat()
    });
    let a = Order::new(&coins[64 + h.div_ceil(4)..], 46).route(a);
    // Health tests: few positions are fixed or stay next to a neighbour, and the signs and z_rej are far from constant.
    let (o, few) = (
        |i: usize| a[i][r + 1] as usize | (a[i][r + 2] as usize) << 8,
        |n, x: &dyn Fn(usize) -> usize, most| less((1..n).map(|i| zero(x(i)) as usize & 1).sum(), most),
    );
    let moved = few(2 * h, &|i| o(i) ^ i, 64) & few(2 * h, &|i| o(i) ^ (o(i - 1) + 1), 64) & few(2 * h, &|i| (o(i) + 1) ^ o(i - 1), 64);
    let signs = few(2 * h, &|i| (a[i][r] ^ a[i - 1][r]) as usize, 64 + 3 * h / 2);
    (moved & signs & few(64, &|i| (coins[i] ^ coins[i - 1]) as usize, 48) != 0).then_some(())?;
    // The columns: z on B_2; x and then z on the permuted positions and B_1; the functional.
    let column = |j: usize| match (j.checked_sub(w).map(|j| j / k), j.wrapping_sub(w) % k) {
        (None, _) => f.negs(&t[k + j]),
        (Some(0), i) if i < h => f.sum(f.half, &a[2 * i][..r], f.neg(f.mul(f.al, f.half)), &a[2 * i + 1]),
        (Some(0), i) => unit(r + 1, i),
        (Some(1), i) if i < h => f.sum(1, &a[2 * i][..r], f.al, &a[2 * i + 1]),
        (Some(1), i) => f.negs(&t[i]),
        _ => t[r].to_vec(),
    };
    let c = Mat::of(w + 2 * k + 1, r, |j| column(j)[..r].to_vec());
    drop((a, t));
    let mut c = { c }.t();
    c.solve(f, 0..k, 0..w, false, ALL)?;
    c.mix(f, w, &Mat::of(MIX.min(h), h - MIX.min(h), |i| f.times(1, &own[i * h..][..h - MIX.min(h)])));
    let on = bits(&c.clear(f, w..k, w..w + k, true, ALL)?, w + k);
    let (p, n) = split(&on[w..], k);
    (p.len() == h).then_some(())?;
    // Rows (z_N, x_N, functional) for H, and for the other basis vectors reduced modulo H.
    let part = |y: &[u8]| [&pick(&y[w + k..], &n), &pick(&y[w..], &n), &y[w + 2 * k..]].concat();
    let other = |i: usize| &c[if i < w { i } else { h + i }];
    let (ba, mut y) = (Mat::of(h, g + 1, |i| part(&c[w + i])), Mat::of(g, g + 1, |i| part(other(i))));
    let mut ga = Mat::of(g, 2 * g, |i| [&y[i][..w], &unit(g, i)[w..], &f.negs(&y[i][w..g]), &f.negs(&other(i)[..w])].concat());
    let a = ba.part(0..h, w..g);
    let m = Mat::of(h, h, |i| pick(&c[w + i][w + k..], &p)).plus(f, false, &a, &ba.part(0..h, 0..w).t());
    drop(c);
    y.solve(f, 0..g, 0..g, true, ALL)?;
    let tags = ba.part(0..h, g..g + 1).plus(f, true, &a, &y.part(w..g, g..g + 1));
    let tags: Vec<u8> = (0..r).map(|i| if i < h { tags[i][0] } else { y[(i - h + w) % g][g] }).collect();
    write(f, &on[w..], &[upper(&m, h, 0, 1), (0..h).map(|i| &ba[i][..g]).collect::<Vec<_>>().concat(), tags].concat(), out);
    out.extend(&coins[..64]);
    // A column of X has no pivot if it depends on earlier ones.
    let e = g.saturating_sub(MARKS);
    ga.solve(f, 0..g, 0..e, true, ALL)?;
    let marks = [vec![0; e], ga.part(e..g, e..g).t().exact(f, g - e, g - e).iter().map(|p| zero((p ^ NONE) as usize)).collect()].concat();
    turn(f, &mut ga, &marks, [1, 1]);
    ga.solve(f, e..g, e..g, true, ALL)?;
    Some(write(f, &marks, &upper(&ga, g, g, 1), out))
}
/// A basis of the subcode C(A), followed by a vector of C + theta that vanishes on the same positions, as rows (z on the blocks,
/// functional, x on the blocks). Pairs of positions inside A give no equation, and equally many pairs outside A give x = z = 0. Their
/// columns and rows come first and form an identity matrix, whose first `skip` rows are omitted. Aborts if it has fewer rows.
fn cut(par: &Params, t: &Mat, on: &[u8]) -> Option<Mat> {
    let (f, [h, _, g, _, r]) = (par.f, par.sizes());
    let [both, none] = [0, 255].map(|x| on.chunks(2).map(|y| (y[0] ^ x) & (y[1] ^ x)).collect::<Vec<_>>());
    let (count, skip) = (both.iter().map(|x| *x as usize & 1).sum(), (h / 4).saturating_sub(6 * h.isqrt() + 6));
    (less(count, skip) == 0).then_some(())?;
    let a = Mat::of(h, r + 1, |j| {
        let mut y = t[j].to_vec();
        (y[j], y[r]) = (2 & on[2 * j] | (f.p - 2) & on[2 * j + 1], f.neg(y[r]));
        y.iter().map(|y| y & !both[j]).collect::<Vec<_>>()
    });
    let mut x = Order::new(&both, 1).route(a).turned(skip..h, 2 * g + 1);
    (0..=r).for_each(|i| x[i][h - skip..].copy_from_slice(&[&t[i][h..], &unit(g, i.wrapping_sub(h))].concat()));
    let mut x = Order::new(&none, 1).route(x);
    (skip..h).for_each(|i| x[i][i - skip] |= less(i, count) & 1);
    x.solve(f, skip..r, 0..h - skip, false, (h, r + 1 - skip))?;
    Some(x.part(h..r + 1, h - skip..x.c))
}
/// Joins two subcodes on B_1: rows (components in B_2, functional) for V (gram = 0, with a last row for tau-bar) or Gamma (gram = 1).
fn glue(par: &Params, a: &Mat, b: &Mat, gram: usize) -> Option<Mat> {
    let (f, [_, w, g, ..]) = (par.f, par.sizes());
    let (u, v) = (|y: &[u8]| [&y[g + 1..g + 1 + w], &y[..w], &y[g..g + 1]].concat(), |y: &[u8]| [&y[g + 1 + w..], &y[w..g]].concat());
    let none = vec![0; 2 * g + 1];
    let mut x = Mat::of(2 * g + 1 - gram, 3 * g + 1, |i| {
        let [a, b] = [[&a[i % g], &none], [&none, &b[i % g]], [&a[g], &b[g]]][i / g];
        [f.sum(1, &u(a), f.p - 1, &u(b)), v(a), v(b)].concat()
    });
    x.solve(f, 0..2 * g, 0..g, false, (g, 2 * g + 1))?;
    let part = |i: usize, j: usize| &x[g + i][g + 1 + j * w..][..w];
    Some(Mat::of(x.r - g, 2 * g + 1, |i| {
        [part(i, 0), part(i, 2), part(i, 1 + 2 * gram), &f.negs(part(i, 3 - 2 * gram)), &x[g + i][g..g + 1]].concat()
    }))
}
/// From C_1, C_0 and the coins for J and I: bases of V (with a last row for tau-bar) and Gamma, and the result of the health test.
pub fn pairs(par: &Params, [one, other]: [Mat; 2], coins: &[u8]) -> Option<([Mat; 2], u8)> {
    let (h, [j, i]) = (par.h, [0, 1].map(|i| Order::new(&coins[92 * par.h * i..][..92 * par.h], 46).half()));
    let shared = |a: &[u8], b: &[u8]| 8 * a.iter().zip(b).map(|(x, y)| (x & y & 1) as usize).sum::<usize>();
    let well = [shared(&i, &j), shared(&i, &i[..h]), shared(&j, &j[..h])]
        .iter()
        .fold(255, |x, &k| x & (less(h, 64) | less(h, k) & less(k, 7 * h)));
    let b = cut(par, &{ other }, &i)?;
    let (a, c) = (cut(par, &one, &j)?, cut(par, &{ one }, &j.iter().map(|x| !x).collect::<Vec<_>>())?);
    Some(([glue(par, &a, &b, 0)?, glue(par, &a, &c, 1)?], well))
}
/// Appends the two objects of the ciphertext. Branches on their bit lists, which are public.
pub fn publish(f: Field, [mut v, mut s]: [Mat; 2], out: &mut Vec<u8>) -> Option<()> {
    let g = s.r;
    let on = bits(&v.clear(f, 0..g, 0..2 * g, true, ALL)?, 2 * g);
    let free = Some(split(&on, 2 * g + 1).1).filter(|x| x.len() == g + 1)?;
    write(f, &on, &(0..=g).map(|i| pick(&v[i], &free)).collect::<Vec<_>>().concat()[..g * (g + 2)], out);
    let marks: Vec<u8> = bits(&s.clear(f, 0..g, 0..g, true, ALL)?, g).iter().map(|x| !x).collect();
    if marks.contains(&255) {
        turn(f, &mut s, &marks, [1, f.p - 1]);
        s.solve(f, 0..g, 0..g, true, ALL)?
    }
    Some(write(f, &marks, &[upper(&s, g, g, 0), (0..g).map(|i| s[i][2 * g]).collect()].concat(), out))
}
/// A mask that is set if the first G rows of c and of `public` span the same space; the latter are unit vectors on the columns piv.
/// A further row of c must equal the last row of `public` modulo this space, except in the last column.
pub fn equal(f: Field, c: &Mat, public: &Mat, (piv, free): (Vec<usize>, Vec<usize>)) -> u8 {
    let (g, mut x) = (piv.len(), Mat::of(c.r, piv.len(), |i| pick(&c[i], &piv)));
    let d = Mat::of(c.r, g + 1, |i| pick(&c[i], &free)).plus(f, true, &x, &Mat::of(g, g + 1, |i| pick(&public[i], &free)));
    let (none, last) = (vec![0; g + 1], pick(&public[g], &free[..g]));
    (0..c.r).fold(full(&x.exact(f, g, g)), |s, i| s & if i < g { same(&d[i], &none) } else { same(&d[i][..g], &last) })
}
/// The inverse of the isometry a, with the z part of the result negated. None if the elimination fails, as for a malformed key.
pub fn back(f: Field, ga: &Mat) -> Option<Mat> {
    let (w, g) = (ga.r / 2, ga.r - 1);
    let mut b = Mat::of(g, 2 * g, |i| [&ga[i][..w], &ga[i][g..g + w], &ga[i][w..g], &ga[i][g + w..2 * g]].concat());
    b.solve(f, 0..g, 0..g, true, ALL).map(|_| b.part(0..g, g..2 * g))
}
/// Steps 1 to 3 of Decaps: for each of the 15 linear systems a vector, and a mask that is set if the vector is a candidate.
pub fn decrypt(par: &Params, ga: &Mat, back: &Mat, v: &Mat, s: &Mat) -> Vec<(Vec<u8>, u8)> {
    let (f, [_, w, g, ..], ka) = (par.f, par.sizes(), par.ka);
    let b = Mat::of(g + 1, g, |i| [&s[i][..w], &f.negs(&s[i][g + w..2 * g])].concat()).times(f, back);
    let gm = Mat::of(g + 1, 2 * g + 1, |i| [&s[i][w..g], &b[i][..w], &s[i][g..g + w], &b[i][w..], &s[i][2 * g..]].concat());
    let forms =
        [ga, &gm].map(|a| v.part(0..g + 1, 0..2 * g).times(f, &Mat::of(g + 1, 2 * g, |i| [&a[i][g..2 * g], &a[i][..g]].concat()).t()));
    // The equations from U_1 to U_4, one in each column (ka coefficients, lambda_j). Rows that have a pivot give zero columns.
    let reads = [0, 1, 2, 3].map(|k| {
        let (a, form, sign) = if k < 2 { (v, forms[k].clone(), f.p - 1) } else { ([ga, &gm][k - 2], forms[k - 2].t(), 1) };
        let mut x = Mat::of(g, g + ka + 1, |i| [&form[i][..g], &a[i][w..w + ka], &f.sum(1, &a[i][2 * g..], sign, &form[i][g..])].concat());
        let piv = x.exact(f, g, g);
        Mat::of(g, ka + 1, |i| choose(zero((piv[i] ^ NONE) as usize), &x[i][g..], &[0; 100])).t()
    });
    let solve = |m: u32| {
        let n = g * m.count_ones() as usize;
        let row = |i| (0..4).filter(|k| m >> k & 1 == 1).map(|k| &reads[k][i]).chain([&unit(ka + 1, i)[..]]).collect::<Vec<_>>().concat();
        let mut x = Mat::of(ka + 1, n + ka + 1, row);
        let one = full(&x.exact(f, ka, n)) & same(&x[ka][..n], &vec![0; n]);
        (f.negs(&x[ka][n..n + ka]), one)
    };
    (1..16).map(solve).collect()
}
