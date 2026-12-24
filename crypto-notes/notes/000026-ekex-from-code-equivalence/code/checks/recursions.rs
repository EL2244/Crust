// The two recursions over the runs of a batch, in double precision. Every input and result is rounded up, so the output is an upper bound.
// With the argument c (classical) or q (quantum): the recursion G. Input: zeta tau k start cap c-bar steps width.
//   The initial values are min(cap, 2^(start-l-j)), for q also at most 2^((start-j)/2). Output: for each l < width, G(J,0,0) for J <= steps.
// Without argument: the recursion Z. Input: tau lg(q) cap c-bar_f steps, then 2 omega-bar_c and omega-bar_c (2 pi_c)^(1/2) for c < c-bar_f, then k_i. Output: B(0..steps).
// The number cap is Lambda_0. The program is called by check.py.
use std::io::*;
fn u(x: f64) -> f64 { f64::from_bits(x.to_bits() + 1) }
fn main() {
    let mut s = String::new();
    stdin().read_to_string(&mut s).unwrap();
    let v: Vec<f64> = s.split_whitespace().map(|x| u(x.parse().unwrap())).collect();
    if std::env::args().len() > 1 {
        let root = std::env::args().nth(1).unwrap() == "q";
        let (la, k, n, most, width) = (v[0], v[2], v[5] as usize, v[6] as usize, v[7] as usize);
        let (low, high) = (u(u(0.6001 * v[1]) + u(1.5 * k)), u(u(0.75 * v[1]) + u(1.5 * k)));
        for shift in 0..width {
            let two = |e: usize| 2f64.powi(v[3] as i32 - e as i32);
            let end: Vec<f64> = (0..most + 2).map(|j| v[4].min(two(j + shift)).min(if root { u(two(j).sqrt()) } else { v[4] })).collect();
            let mut z = vec![end; n + 1];
            for i in 0..=most {
                print!("{:e} ", z[0][0]);
                for c in 0..n {
                    let (these, next) = z.split_at_mut(c + 1);
                    let (x, y) = (&mut these[c][..most - i + 1], &next[0][..most - i]);
                    for j in 0..y.len() {
                        let (g, f, r) = (x[j], x[j + 1], y[j]);
                        let error = u(u((if r <= 1. / 512. { low } else { high }) * r) + u(k * u(r.sqrt())));
                        x[j] = g.min(u(u(f + u(la * u((g - f).max(0.)))) + error));
                    }
                }
            }
            println!();
        }
        return;
    }
    let (ta, lgq, cap, n, top) = (v[0], v[1] as i32, v[2], v[3] as usize, if v[4] > 400. { 280 } else { 160 });
    assert!(v[4] < 721. && v.len() == 5 + 2 * n + v[4] as usize);
    let start: Vec<f64> = (0..top).map(|a| 1.4428 * 0.5f64.powi(a as i32)).collect();
    let (mut z, mut b) = (vec![start.clone(); n + 1], 2f64.powi(lgq + 1));
    println!("{:e}", b);
    for (i, &k) in v[5 + 2 * n..].iter().enumerate() {
        let (low, high) = (u(u(1.2201 * ta) + 8. * k), u(u(1.5 * ta) + 8. * k));
        for c in 0..n {
            let (th, rt, mut r2, mut base) = (v[5 + 2 * c], v[6 + 2 * c], 2. * z[c + 1][0], 0);
            let mut before = f64::INFINITY;
            for a in 0..top {
                let w = &z[c + 1];
                while base < a && w[base + 1] * (a + 1 - base) as f64 <= w[base] * (a - base) as f64 { base += 1 }
                let r = u(w[base] / (a + 1 - base) as f64);
                let own = u(u((if r <= 1. / 512. { low } else { high }) * r) + u(2. * k * u(r.sqrt())));
                let other = u(u(u(th * high) * r2) + u(u(2. * k * rt) * u(r2.sqrt())));
                let old = z[c][a];
                z[c][a] = before.min(u(old + u(own + other)));
                (before, r2) = (old, r);
            }
        }
        z[n] = start.iter().map(|x| u(400f64.max(v[4] + 1.) * cap).min(x * 2f64.powi(i as i32 + 1))).collect();
        for a in 0..top {
            let e = i as i32 + 1 - a as i32 - lgq;
            b = b.min(if e > 0 { u(z[0][a] / e as f64) } else { z[0][a] * 2f64.powi(-e) });
        }
        println!("{:e}", b);
    }
}
