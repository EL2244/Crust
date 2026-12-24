//! The distinguishers.  For six rounds (L,R,X,Y,Z,A,S,T) = (x0,...,x7).
use crate::script::*;
use crate::word::*;

/// The five-round attack with Y in round c and Z in round c+1 of r rounds.
/// part 0: the queries towards the plaintexts and the four encryptions; 1: towards the ciphertexts
/// and four decryptions; 2: all round queries on both sides and the encryptions.
pub fn five(r: usize, c: usize, part: u8) -> Script {
    let mut s = Script::new(r);
    let (y, y2, z) = (s.seed("Y"), s.seed("Y'"), s.seed("Z"));
    let (x, x2) = (s.step("X", &z, c, &y), s.step("X'", &z, c, &y2));
    let z2 = s.name("Z'", &x + &x2 + &z);
    let mut test = X::default();
    if part != 1 {
        let (a, b) = (s.f(c - 1, &x), s.f(c - 1, &x2));
        for (i, (xi, fi, yi)) in [(&x, &a, &y), (&x2, &b, &y), (&x2, &b, &y2), (&x, &a, &y2)].into_iter().enumerate() {
            let (mut u, mut v) = (s.name(&format!("R{}", i), yi + fi), xi.clone());
            for p in (1..c - 1).rev() {
                let n = format!("{}{}", if p == c - 2 { "L" } else { "K" }, i);
                (u, v) = (s.step(&n, &v, p, &u), u)
            }
            let e = s.e(true, &u, &v, &format!("S{}", i), &format!("T{}", i));
            test = test + &e.0;
        }
    }
    if part != 0 {
        let (a, b) = (s.f(c + 1, &z), s.f(c + 1, &z2));
        for (i, (zi, fi, yi)) in [(&z, &a, &y), (&z2, &b, &y), (&z, &a, &y2), (&z2, &b, &y2)].into_iter().enumerate() {
            let (mut u, mut v) = (zi.clone(), s.name(&format!("A{}", i), yi + fi));
            for p in c + 2..=r {
                (v, u) = (s.step("", &u, p, &v), v)
            }
            if part == 1 {
                test = test + &s.e(false, &u, &v, "", "").1
            }
        }
    }
    s.test = Some(test);
    s
}

/// The worked examples of the paper, with the names used there.
pub fn example(which: &str) -> Script {
    let mut s = Script::new(if which == "five5" { 5 } else { 6 });
    let build = |s: &mut Script, c: &X, a: &X, j: usize| {
        let l = s.step(&format!("l{}", j), c, 1, a);
        let (u, v) = s.e(true, &l, a, &format!("s{}", j), &format!("t{}", j));
        s.step(&format!("b{}", j), &v, 6, &u)
    };
    match which {
        "five" | "five5" => {
            let (y, y2, z) = (s.seed("y"), s.seed("y'"), s.seed("z"));
            let (x, x2) = (s.step("x", &z, 3, &y), s.step("x'", &z, 3, &y2));
            let (f, f2) = (s.f(2, &x), s.f(2, &x2));
            let mut test = X::default();
            for (n, xi, fi, yi) in [("a", &x, &f, &y), ("", &x, &f, &y2), ("", &x2, &f2, &y), ("a'", &x2, &f2, &y2)] {
                let a = s.name(n, yi + fi);
                let l = s.step("", xi, 1, &a);
                test = test + &s.e(true, &l, &a, "", "").0;
            }
            s.test = Some(test);
        }
        "three" => {
            let (c, a2, a3) = (s.seed("c"), s.seed("a2"), s.seed("a3"));
            let (b2, b3) = (build(&mut s, &c, &a2, 2), build(&mut s, &c, &a3, 3));
            let a1 = s.name("a1", &a2 + &b2 + &b3);
            let b1 = build(&mut s, &c, &a1, 1);
            let bb = s.name("bbar", &a1 + &a2 + &b1);
            s.f(5, &bb);
        }
        "four" => {
            let (c, a2, a3) = (s.seed("c"), s.seed("a2"), s.seed("a3"));
            let (b2, b3) = (build(&mut s, &c, &a2, 2), build(&mut s, &c, &a3, 3));
            let a1 = s.name("a1", &a2 + &b2 + &b3);
            let b1 = build(&mut s, &c, &a1, 1);
            let a4 = s.name("a4", &a3 + &b3 + &a1 + &a2 + &b1);
            let b4 = build(&mut s, &c, &a4, 4);
            s.f(5, &(&a3 + &a4 + &b4));
            s.f(2, &c);
        }
        "xor" => {
            let c = s.seed("c");
            let a: Vec<X> = (1..=3).map(|j| s.seed(&format!("a{}", j))).collect();
            let b: Vec<X> = (0..3).map(|j| build(&mut s, &c, &a[j], j + 1)).collect();
            for i in 0..3 {
                for j in 0..3 {
                    if i != j {
                        let f = s.f(5, &(&a[i] + &a[j] + &b[j]));
                        s.name(&format!("f{}{}", i + 1, j + 1), f);
                    }
                }
            }
            s.f(2, &c);
        }
        "meet" => {
            let (x6, t) = (s.seed("s"), [s.seed("t1"), s.seed("t2")]);
            let (mut c, mut y) = (vec![], vec![]);
            for j in 0..2 {
                let (l, a) = s.e(false, &x6, &t[j], &format!("l{}", j + 1), &format!("a{}", j + 1));
                c.push(s.step(&format!("c{}", j + 1), &l, 1, &a));
                y.push(s.step(&format!("y{}", j + 1), &a, 2, &c[j]));
            }
            let y1 = s.seed("y'1");
            let y2 = s.name("y'2", &y1 + &y[0] + &t[0] + &y[1] + &t[1]);
            let o = [s.f(3, &y1), s.f(3, &y2)];
            let mut b = vec![];
            for i in 0..2 {
                for j in 0..2 {
                    let z = s.name(&format!("z{}{}", i + 1, j + 1), &c[j] + &o[i]);
                    b.push(s.step(&format!("b{}{}", i + 1, j + 1), &y[j], 4, &z))
                }
            }
            for i in 0..4 {
                let f = s.f(5, &b[i]);
                s.name(&format!("f{}{}", i / 2 + 1, i % 2 + 1), f);
            }
            s.f(6, &x6);
        }
        _ => panic!("unknown example"),
    }
    s
}

/// From (R, X) backwards through the cipher down to the input A of round 5.
fn wrap(s: &mut Script, x: &X, r: &X, i: &str) -> (X, X) {
    let l = s.step(&format!("L{}", i), x, 1, r);
    let (mut u, mut v) = s.e(true, &l, r, &format!("S{}", i), &format!("T{}", i));
    for p in (6..=s.r).rev() {
        (u, v) = (s.step(&if p == 6 { format!("A{}", i) } else { String::new() }, &v, p, &u), u)
    }
    (u, v)
}
/// The distinguisher with three chains for r rounds.
pub fn three_chains(r: usize) -> Script {
    let mut s = Script::new(r);
    let (x, r2, r3) = (s.seed("X"), s.seed("R2"), s.seed("R3"));
    let (a2, a3) = (wrap(&mut s, &x, &r2, "2").0, wrap(&mut s, &x, &r3, "3").0);
    let r1 = s.name("R1", &r2 + &a2 + &a3);
    let a1 = wrap(&mut s, &x, &r1, "1").0;
    let ab = s.name("Abar", &a1 + &r1 + &r2);
    s.f(5, &ab);
    s
}
/// The example with m chains.  trigger 0: F2(c); 1: F5(b_j); 2: F5(a_i + a_j + b_j).  Then queries at x2 or x5 of chains Z_ij.
pub fn many(m: usize, trigger: usize, g: &mut Rng) -> Script {
    let mut s = Script::new(6);
    let c = s.seed("");
    let (mut a, mut b, mut x6): (Vec<X>, Vec<X>, Vec<X>) = (vec![], vec![], vec![]);
    for j in 0..m {
        let t = match if j < 2 { 0 } else { g.below(8) } {
            0 => s.seed(""),
            1 => (0..1 + g.below(5)).fold(X::default(), |x, _| {
                let i = g.below(s.ops.len());
                x + &X(vec![2 * i as u32 + (matches!(s.ops[i], Op::E(..)) && g.chance(1, 2)) as u32])
            }),
            2 | 3 => (0..3 + 2 * g.below(2)).fold(X::default(), |x, _| x + &[&a, &b][g.below(2)][g.below(j)]),
            4 => {
                let (i, k) = (g.below(j), g.below(j));
                &a[i] + &b[i] + &a[k] + &b[k] + &a[g.below(j)]
            }
            _ => {
                let i = g.below(j);
                &a[i] + &b[i] + &b[g.below(j)]
            }
        };
        let t = if a.contains(&t) { s.seed("") } else { t };
        let (u, v) = wrap(&mut s, &c, &t, "");
        a.push(t);
        b.push(u);
        x6.push(v);
    }
    let pair = |g: &mut Rng| {
        let i = g.below(m);
        (i, (i + 1 + g.below(m - 1)) % m)
    };
    let (i, j) = pair(g);
    match trigger {
        0 => s.f(2, &c),
        1 => s.f(5, &b[j]),
        _ => s.f(5, &(&a[i] + &a[j] + &b[j])),
    };
    for _ in 0..g.below(2 * m) {
        let (i, j) = pair(g);
        if g.chance(1, 2) {
            s.f(5, &(&a[i] + &a[j] + &b[j]));
        } else {
            let t = s.step("", &x6[i], 5, &b[i]) + &s.step("", &x6[j], 5, &b[j]) + &c;
            s.f(2, &t);
        }
    }
    s
}
/// Many chains through the cipher with related words.
/// shape 0: common X, and R_j a sum of earlier R's and A's; 1: up to three values of X, related by S's;
/// 2: common R without the query F1(R), and L_j a sum of earlier L's, S's and Z's;
/// 3: chains built by encryption (common X) and by decryption (common A) together; 4: as 3 under three keys;
/// 5: common X, R_j any sum of three earlier R's and A's, many crossed inputs of round 5;
/// 6: decryptions with a common S, evaluated in rounds 1 and 2, and crossed chains in rounds 3, 4, 5;
/// 7 (r = 6): a tree of wraparound chains of all types of length at most 2 that share endpoints, with sums of three or five words.
pub fn family(r: usize, n: usize, shape: u8, early: usize, g: &mut Rng) -> Script {
    let mut s = Script::new(r);
    let x = s.seed("X");
    let mut xs = vec![x.clone()];
    let (mut rs, mut aa, mut ss): (Vec<X>, Vec<X>, Vec<X>) = (vec![], vec![], vec![]);
    let sum = |g: &mut Rng, p: &Vec<X>, q: &Vec<X>| {
        let (i, l) = (g.below(p.len()), g.below(q.len()));
        let m = if g.chance(2, 3) && i < q.len() && i != l { i } else { (l + 1 + g.below(q.len() - 1)) % q.len() };
        &p[i] + &q[l] + &q[m]
    };
    if shape == 2 {
        let (mut ls, mut ev) = (vec![], vec![]);
        for j in 0..n {
            let l = if j < 2 || g.chance(1, 6) { s.seed("") } else { sum(g, &ls, &ev) };
            let (mut u, mut v) = s.e(true, &l, &x, "", "");
            for p in (7..=r).rev() {
                (u, v) = (s.step("", &v, p, &u), u)
            }
            ls.push(l);
            ev.push(u.clone());
            let depth = g.below(4);
            for p in (7 - depth.min(2)..=6).rev() {
                (u, v) = (s.step("", &v, p, &u), u)
            }
            if depth >= 2 {
                ev.push(u.clone());
                aa.push(u)
            }
            if j >= 1 && g.chance(early, 4) {
                let t = sum(g, &ev, &ls);
                s.f([4, 4, 2, 6][g.below(4)], &t);
            }
        }
        if aa.is_empty() || g.chance(1, 2) {
            s.f(1, &x);
        } else {
            let z = aa[g.below(aa.len())].clone();
            s.f(4, &z);
        }
        return s;
    }
    if shape == 5 {
        for j in 0..n {
            let pool: Vec<X> = rs.iter().chain(aa.iter()).cloned().collect();
            let t = if j < 2 || g.chance(1, 3) {
                s.seed("")
            } else if g.chance(1, 2) {
                sum(g, &rs, &aa)
            } else {
                sum(g, &pool, &pool)
            };
            let rj = if rs.contains(&t) { s.seed("") } else { t };
            aa.push(wrap(&mut s, &x, &rj, "").0);
            rs.push(rj);
        }
        let dense = g.below(5);
        for i in 0..n {
            for j in 0..n {
                let t = &rs[i] + &rs[j] + &aa[j];
                if early > 0 && !aa.contains(&t) && g.chance(dense, 4) {
                    s.f(5, &t);
                }
            }
        }
        if g.chance(1, 2) {
            s.f(2, &x);
        } else {
            let a = aa[g.below(n)].clone();
            s.f(5, &a);
        }
        return s;
    }
    if shape == 6 {
        let (mut cs, mut ys, mut ds) = (vec![], vec![], vec![]);
        for _ in 0..(n + 1) / 2 {
            let t = if ds.len() >= 2 && g.chance(1, 3) { sum(g, &ys, &ds) } else { s.seed("") };
            let (mut u, mut v) = (x.clone(), t.clone());
            for p in 7..=r {
                (v, u) = (s.step("", &u, p, &v), v)
            }
            let (l, a) = s.e(false, &u, &v, "", "");
            let c = s.step("", &l, 1, &a);
            let y = s.step("", &a, 2, &c);
            ds.push(&y + &t);
            cs.push(c);
            ys.push(y);
        }
        let mut others = vec![s.seed("")];
        for _ in 1..n / 2 {
            let t = if ds.len() >= 2 && g.chance(3, 4) { sum(g, &others, &ds) } else { s.seed("") };
            if !others.contains(&t) {
                others.push(t)
            }
        }
        let dense = 2 + g.below(3);
        for y in &others {
            let o = s.f(3, y);
            for j in 0..cs.len() {
                if g.chance(dense, 4) {
                    let b = s.step("", &ys[j], 4, &(&cs[j] + &o));
                    if early > 0 && g.chance(dense, 4) {
                        s.f(5, &b);
                    }
                }
            }
        }
        if g.chance(2, 3) {
            s.f(6, &x);
        } else {
            let y = ys[g.below(ys.len())].clone();
            s.f(3, &y);
        }
        return s;
    }
    if shape == 7 {
        let mut at: [Vec<X>; 2] = [vec![x.clone()], vec![s.seed("")]];
        let mut ends: Vec<(usize, X)> = vec![];
        let long = g.below(3);
        let word = |s: &mut Script, g: &mut Rng, at: &[Vec<X>; 2], p: usize| {
            let c = &at[p % 2];
            if g.chance(1, 4) {
                s.seed("")
            } else {
                (0..if g.chance(long, 4) { 5 } else { 3 }).fold(X::default(), |a, _| a + &c[g.below(c.len())])
            }
        };
        for _ in 0..n {
            // the endpoint (p, b) is shared with an earlier chain; a is the neighbouring coordinate on the new chain
            let (p, mut b) =
                if ends.is_empty() { (1 + g.below(6), s.seed("")) } else { ends[g.below(ends.len())].clone() };
            let (m, first) = (p > 3, b.clone());
            let round = |i: usize| if m { 7 - i } else { i };
            let mut a = word(&mut s, g, &at, p + 1);
            let mut seen = vec![(p, b.clone()), (p + 1, a.clone())];
            for i in (1..round(p)).rev() {
                (a, b) = (s.step("", &b, round(i), &a), a);
                seen.push((round(i) + 1, a.clone()))
            }
            let (mut u, mut v) = if m {
                let y = s.e(false, &b, &a, "", "");
                (y.1, y.0)
            } else {
                s.e(true, &a, &b, "", "")
            };
            seen.push((round(6), u.clone()));
            seen.push((round(6) + 1, v.clone()));
            let room = 3 - round(p);
            let depth = if g.chance(3, 4) { room } else { g.below(room + 1) };
            for i in 0..depth {
                (u, v) = (s.step("", &v, round(6 - i), &u), u);
                seen.push((round(6 - i) + 1, u.clone()))
            }
            if ends.is_empty() {
                ends.push((p, first))
            }
            ends.push((round(6 - depth), u));
            for (i, y) in seen {
                if !at[i % 2].contains(&y) {
                    at[i % 2].push(y)
                }
            }
            for _ in 0..g.below(early + 1) {
                let i = 1 + g.below(6);
                let y = word(&mut s, g, &at, i);
                if ends.contains(&(i, y.clone())) {
                    continue;
                }
                let o = s.f(i, &y);
                let t = &o + &at[(i + 1) % 2][g.below(at[(i + 1) % 2].len())];
                at[i % 2].push(y);
                at[(i + 1) % 2].push(t)
            }
        }
        let (p, b) = ends[g.below(ends.len())].clone();
        s.f(p, &b);
        return s;
    }
    let common = s.seed("A");
    for j in 0..n {
        if shape == 4 {
            s.key = [0, 0, 1, 2][g.below(4)]
        }
        if shape >= 3 && r == 6 && j >= 2 && g.chance(1, 2) {
            let a = if g.chance(1, 2) {
                common.clone()
            } else if g.chance(1, 2) {
                aa[g.below(aa.len())].clone()
            } else {
                sum(g, &aa, &rs)
            };
            let sj = if xs.len() >= 2 && g.chance(2, 3) {
                sum(g, &ss, &xs)
            } else if g.chance(1, 3) {
                ss[g.below(ss.len())].clone()
            } else {
                s.seed("")
            };
            let t = s.step("", &a, 6, &sj);
            let (l, rj) = s.e(false, &sj, &t, "", "");
            xs.push(s.step("", &l, 1, &rj));
            rs.push(rj);
            aa.push(a);
            ss.push(sj);
        } else {
            if shape == 1 && j >= 2 && xs.len() < 3 && g.chance(1, 2) {
                let t = sum(g, &xs, &ss);
                xs.push(t)
            }
            let rj = if j < 2 || g.chance(1, 8) {
                s.seed(&format!("R{}", j + 1))
            } else if shape == 1 && g.chance(1, 3) {
                rs[g.below(j)].clone()
            } else {
                let t = sum(g, &rs, &aa);
                s.name(&format!("R{}", j + 1), t)
            };
            let xj = xs[g.below(xs.len())].clone();
            let (a, sj) = wrap(&mut s, &xj, &rj, &format!("{}", j + 1));
            rs.push(rj);
            aa.push(a);
            ss.push(sj);
        }
        if j >= 1 && j + 1 < n && g.chance(early, 4 * n.max(4) / 2) {
            let t = sum(g, &aa, &rs);
            s.f(5, &t);
        }
    }
    match g.below(4) {
        0 => s.f(2, &x),
        1 => {
            let a = aa[g.below(n)].clone();
            s.f(5, &a)
        }
        2 if shape != 0 => {
            let t = sum(g, &xs, &ss);
            s.f(2, &t)
        }
        _ => {
            let t = sum(g, &aa, &rs);
            s.f(5, &t)
        }
    };
    s
}
/// Seurin's attack on the ten-round simulator of 2009 (r = 10, m = 5, d = 9).  The first chain is evaluated backwards
/// down to the input of round m, the second and third down to the query to round d.
pub fn ten(r: usize, m: usize, d: usize) -> Script {
    let mut s = Script::new(r);
    let back = |s: &mut Script, mut a: X, mut b: X, from: usize, to: usize, tag: &str| {
        for p in (1..=from).rev() {
            (a, b) = (s.step(&format!("x{}{}", p - 1, tag), &b, p, &a), a)
        }
        (a, b) = s.e(true, &a, &b, &format!("x{}{}", r, tag), &format!("x{}{}", r + 1, tag));
        for p in (to..=r).rev() {
            (a, b) = (s.step(&format!("x{}{}", p - 1, tag), &b, p, &a), a)
        }
        (a, b)
    };
    let (x1, x2, x1b) = (s.seed("x1"), s.seed("x2"), s.seed("x1b"));
    let (xm, xn) = back(&mut s, x1.clone(), x2.clone(), 1, m + 1, "");
    back(&mut s, x1b.clone(), x2.clone(), 1, d, "b");
    let xp = s.name(&format!("x{}p", m), &xm + &x1 + &x1b);
    let yp = s.step(&format!("x{}p", m - 1), &xn, m, &xp);
    back(&mut s, yp.clone(), xm.clone(), m - 1, d, "t");
    let zp = s.step(&format!("x{}p", m + 1), &yp, m, &xm);
    s.vertices.push((m, 0, xp, zp));
    s
}
/// The configurations for which the auxiliary rules of the simulator of 2008 were made.
pub fn auxiliary(which: &str) -> Script {
    let mut s = Script::new(6);
    match which {
        "virtual" => {
            // two encryptions with a common R, evaluated from below; F1(R) comes last
            let (r, l1, l2) = (s.seed("R"), s.seed("L1"), s.seed("L2"));
            let mut z = vec![];
            for l in [&l1, &l2] {
                let (a, b) = s.e(true, l, &r, "", "");
                let x5 = s.step("", &b, 6, &a);
                z.push(s.step("", &a, 5, &x5))
            }
            s.f(4, &(&z[0] + &l1 + &l2));
            s.f(4, &(&z[1] + &l1 + &l2));
            s.f(1, &r);
        }
        "xor1" => {
            // two chains with a common X; both crossed inputs of round 5; then F2(X)
            let (x, r1, r2) = (s.seed("X"), s.seed("R1"), s.seed("R2"));
            let (a1, a2) = (wrap(&mut s, &x, &r1, "1").0, wrap(&mut s, &x, &r2, "2").0);
            s.f(5, &(&a1 + &r1 + &r2));
            s.f(5, &(&a2 + &r1 + &r2));
            s.f(2, &x);
        }
        _ => {
            // two chains with a common Y, known in rounds 4, 5, 6, and the chain (R2, X1)
            let (y, mut c) = (s.seed("Y"), vec![]);
            for i in ["1", "2"] {
                let z = s.seed(&format!("Z{}", i));
                let a = s.step(&format!("A{}", i), &y, 4, &z);
                let x6 = s.step(&format!("S{}", i), &z, 5, &a);
                let t = s.step(&format!("T{}", i), &a, 6, &x6);
                let (l, r) = s.e(false, &x6, &t, &format!("L{}", i), &format!("R{}", i));
                c.push((z, l, r));
            }
            let y2 = s.name("Y'", &y + &c[0].2 + &c[1].2);
            let third = |s: &mut Script| {
                let (a, b) = s.e(true, &(&c[1].1 + &c[0].0 + &c[1].0), &c[1].2, "S'", "T'");
                s.step("A'", &b, 6, &a)
            };
            if which == "xor2" {
                let a = third(&mut s);
                s.f(5, &a);
                s.f(3, &y2);
            } else {
                let o = s.f(3, &y2);
                third(&mut s);
                let _ = o;
            }
            s.f(3, &y);
        }
    }
    s
}
/// Scripts against the simulator without the checks of the first kind ("first"), or without the checks (u6, u1, u1, u5).
pub fn omitted(which: &str) -> Script {
    let mut s = Script::new(6);
    let down = |s: &mut Script, l: &X, r: &X| {
        let (u, v) = s.e(true, l, r, "", "");
        let a = s.step("", &v, 6, &u);
        let z = s.step("", &u, 5, &a);
        (a, z)
    };
    let up = |s: &mut Script, z: &X| {
        let a = s.seed("");
        let u = s.step("", z, 5, &a);
        let v = s.step("", &a, 6, &u);
        (s.e(false, &u, &v, "", ""), a)
    };
    if which == "first" {
        // two encryptions with a common R reach round 4 in the same query
        let (r, l, l2) = (s.seed(""), s.seed(""), s.seed(""));
        let (z, z2) = (down(&mut s, &l, &r).1, down(&mut s, &l2, &r).1);
        let (l3, r3) = up(&mut s, &z).0;
        let z4 = down(&mut s, &(&l3 + &z + &z2), &r3).1;
        s.f(4, &(&z + &z2 + &z4));
        s.f(1, &r3);
    } else {
        // four chains in rounds 5, 6, 1; the first and the last get the same Y
        let (x, r1, r2) = (s.seed(""), s.seed(""), s.seed(""));
        let l1 = s.step("", &x, 1, &r1);
        down(&mut s, &l1, &r1);
        let l2 = s.step("", &x, 1, &r2);
        let (a2, z2) = down(&mut s, &l2, &r2);
        let ((l3, r3), a3) = up(&mut s, &z2);
        let x3 = s.step("", &l3, 1, &r3);
        let r4 = &r1 + &r2 + &r3 + &a2 + &a3;
        let l4 = s.step("", &x3, 1, &r4);
        down(&mut s, &l4, &r4);
        s.f(2, &x);
    }
    s
}
/// An encryption followed by F1, F2, F6, F5.
pub fn outer() -> Script {
    let mut s = Script::new(6);
    let (l, r) = (s.seed("L"), s.seed("R"));
    let (a, b) = s.e(true, &l, &r, "S", "T");
    let x = s.step("X", &l, 1, &r);
    s.f(2, &x);
    let y = s.step("A", &b, 6, &a);
    s.f(5, &y);
    s
}
/// Scripts that make the simulator work hard.
pub fn growth(which: &str, m: usize) -> Script {
    let mut s = Script::new(6);
    let seeds = |s: &mut Script, n: usize| (0..n).map(|_| s.seed("")).collect::<Vec<_>>();
    match which {
        "meet" => {
            // m^2 points at which rounds 1, 2 meet rounds 4, 5
            let c = s.seed("");
            let o2: Vec<X> = seeds(&mut s, m).iter().map(|x| s.f(2, x)).collect();
            let o4: Vec<X> = seeds(&mut s, m).iter().map(|x| s.f(4, x)).collect();
            for o in &o4 {
                s.f(1, &(&c + o));
            }
            for o in &o2 {
                s.f(5, &(&c + o));
            }
        }
        "tight" => {
            // F3(a_i), F5(a_i), F6(F3(a_i)), F2(F5(a_i))
            let a = seeds(&mut s, m);
            let (o3, o5): (Vec<X>, Vec<X>) = a.iter().map(|x| (s.f(3, x), s.f(5, x))).unzip();
            for o in &o3 {
                s.f(6, o);
            }
            for o in &o5 {
                s.f(2, o);
            }
        }
        "crossed" => {
            // common X, R_j = R_i + A_i + A_l
            let x = s.seed("");
            let mut rs = seeds(&mut s, 2);
            let mut aa: Vec<X> = rs.iter().map(|r| wrap(&mut s, &x, r, "").0).collect();
            for j in 2..m {
                let t = &rs[0] + &aa[0] + &aa[j - 1];
                aa.push(wrap(&mut s, &x, &t, "").0);
                rs.push(t)
            }
            s.f(2, &x);
        }
        _ => panic!("unknown script"),
    }
    s
}
/// A random script: partial chains that start at vertices made of fresh words, shared words or sums of
/// three known coordinates of the same parity, and are extended in either direction.
pub fn random(r: usize, steps: usize, keys: usize, g: &mut Rng) -> Script {
    let mut s = Script::new(r);
    let mut at: Vec<Vec<X>> = vec![vec![]; r + 2];
    let mut ends: Vec<[(usize, u8, X, X); 2]> = vec![];
    let (fresh, grow) = (1 + g.below(3), 2 + g.below(5));
    let outer = g.below(3);
    while s.queries() < steps {
        let j = if ends.is_empty() || g.chance(1, grow) {
            let i = if g.below(3) < outer { [0, 1, r - 1, r][g.below(4)] } else { g.below(r + 1) };
            let mut w = vec![];
            for p in [i, i + 1] {
                let cls: Vec<&X> =
                    (0..r + 2).filter(|c| c % 2 == p % 2 || r % 2 == 1).flat_map(|c| at[c].iter()).collect();
                let t = g.below(6 + fresh);
                let x = if t < 3 && !at[p].is_empty() {
                    at[p][g.below(at[p].len())].clone()
                } else if t < 6 && cls.len() >= 3 {
                    cls[g.below(cls.len())] + cls[g.below(cls.len())] + cls[g.below(cls.len())]
                } else {
                    s.seed("")
                };
                if !at[p].contains(&x) {
                    at[p].push(x.clone())
                }
                w.push(x);
            }
            let st = (i, g.below(keys) as u8, w[0].clone(), w[1].clone());
            ends.push([st.clone(), st]);
            ends.len() - 1
        } else if g.chance(2, 3) {
            ends.len() - 1
        } else {
            g.below(ends.len())
        };
        let d = g.below(2);
        let (i, k, a, b) = ends[j][d].clone();
        s.key = k;
        // a query that the script has made before is not repeated
        let f = |s: &mut Script, p: usize, x: &X| match s
            .ops
            .iter()
            .position(|o| matches!(o, Op::F(q, l, y) if *q == p && *l == k && y == x))
        {
            Some(n) => X(vec![2 * n as u32]),
            None => s.f(p, x),
        };
        let new = if d == 1 {
            if i == r {
                let y = s.e(false, &a, &b, "", "");
                (0, k, y.0, y.1)
            } else {
                let c = &a + &f(&mut s, i + 1, &b);
                (i + 1, k, b, c)
            }
        } else if i == 0 {
            let y = s.e(true, &a, &b, "", "");
            (r, k, y.0, y.1)
        } else {
            let c = &b + &f(&mut s, i, &a);
            (i - 1, k, c, a)
        };
        for (p, x) in [(new.0, &new.2), (new.0 + 1, &new.3)] {
            if !at[p].contains(x) {
                at[p].push(x.clone())
            }
        }
        ends[j][d] = new;
    }
    s
}
