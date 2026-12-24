//! The values along a run are linear in the coins x. They must have the same distribution for the bits (0,0) and (1,1).
use super::*;

fn text(file: &str) -> String {
    std::fs::read_to_string(format!("{}/params/{file}.txt", env!("CARGO_MANIFEST_DIR"))).unwrap()
}
/// What a reader of the openings sees on marked coordinate i; the last value is that of round 0.
fn chain(party: &Party, alice: &mut Run, bob: &Run, i: usize) -> Vec<u8> {
    let (f, m) = (party.par.f, party.par.shape.len());
    // If the first syndrome is uniform, the proof gives it this value.
    let (mut v, mut row) = (f.add(bob.x[i][m + i / 2], f.neg(party.series(&alice.x[i], m - 1 + i / 2))), vec![]);
    for t in (0..m).rev() {
        party.word(alice, t);
        v = choose(alice.own(t), alice.z[i], v);
        row.push(v);
        if t > 0 {
            v = f.add(f.neg_if(bob.negates(t), v), party.offset(bob, t)[i]);
            row.push(v);
            v = f.add(v, party.shifts(alice, t, &[]).unwrap().0[i]);
        }
    }
    row
}
/// Adds a row to a reduced echelon basis.
fn insert(f: Field, rows: &mut Vec<Vec<u8>>, mut row: Vec<u8>) {
    rows.iter().for_each(|y| {
        let c = f.neg(row[y.iter().position(|x| *x != 0).unwrap()]);
        f.add_multiple(&mut row, c, y)
    });
    if let Some(j) = row.iter().position(|x| *x != 0) {
        let c = f.inverse(row[j]);
        f.scale(&mut row, c);
        rows.iter_mut().map(|y| (f.neg(y[j]), y)).for_each(|(c, y)| f.add_multiple(y, c, &row));
        rows.push(row);
    }
}
/// The span of: the difference between Alice's candidate and the value of coset a, all values, and the marked parts of both last openings.
fn span(par: &Params, a: u8, b: u8, fault: usize) -> Vec<Vec<u8>> {
    let (f, l, party, mut rows) = (par.f, par.shape.len() + 2, Party::new(par, vec![0; 64]), vec![]);
    for unit in (0..8 * l + 4).filter(|u| u / l / 4 != 1 || u % l > 0) {
        let [mut alice, bob] = [(a, 0), (b, 4)].map(|(bit, from)| {
            let x = [0, 1, 2, 3].map(|i| (0..l).map(|j| ((from + i) * l + j == unit) as u8).collect());
            Run { number: 0, bit, x, z: vec![], z_others: vec![] }
        });
        let seen = [0, 1, 2, 3].map(|i| chain(&party, &mut alice, &bob, i));
        let ([mut more, mut made], mut claim) = (bob.names(f, [0, 1, 2, 3].map(|i| (8 * l + i == unit) as u8)), alice.pairs(f, 0));
        let mut carried = [0, 1, 4, 4, 2, 3].map(|i| seen.get(i).map_or(0, |x| x[2 * l - 6]));
        bob.order().iter().filter(|s| s[2] != 0).for_each(|s| carried.swap(s[0] as usize, s[1] as usize));
        match fault {
            1 => more[3] = 0,
            2 => more[4] = 0,
            3 => made[5] = 0,
            4 => made[2] = f.neg(made[2]),
            5 => claim[3] = f.neg(claim[3]),
            6 => made[1] = f.neg(made[1]),
            _ => (),
        }
        let mut strings = [core::array::from_fn(|i| f.add(carried[i], more[i])), made];
        strings.swap(0, b as usize);
        let gap = [2 * a as usize, 2 * a as usize + 1].map(|i| f.add(strings[a as usize][i], f.neg(claim[i])));
        assert!(strings[0][2..4] == [0, 0] && strings[1][..2] == [0, 0]);
        insert(f, &mut rows, [&gap[..], &seen.concat(), &strings.concat()].concat());
    }
    rows.sort();
    rows
}
/// Each fault changes the distribution; equal keys would not show it.
#[test]
fn values_have_the_same_distribution_for_equal_bits() {
    for file in ["test/toy1", "test/toy2", "test/toy3"] {
        for fault in 0..8 {
            let mut par = Params::parse(&text(file)).unwrap();
            par.lambda[3] = par.f.add(par.lambda[3], (fault == 7) as u8);
            let [x, y] = [0, 1].map(|a| span(&par, a, a, fault));
            assert!((x == y) == (fault == 0) && x.iter().all(|r| r[..2] == [0, 0]), "{file} {fault}");
        }
        // For unequal bits the gap is uniform.
        let par = Params::parse(&text(file)).unwrap();
        assert!([0, 1].iter().all(|a| span(&par, *a, 1 - a, 0).iter().filter(|r| r[..2] != [0, 0]).count() == 2));
    }
}
/// The same for the 121 rounds of eKEX.
#[test]
fn so_do_those_of_ekex() {
    let mut par = Params::parse(&text("eKEX-321")).unwrap();
    let [x, y] = [0, 1].map(|a| span(&par, a, a, 0));
    assert!(x == y && x.iter().all(|r| r[..2] == [0, 0]));
    assert!([0, 1].iter().all(|a| span(&par, *a, 1 - a, 0).iter().filter(|r| r[..2] != [0, 0]).count() == 2));
    let j = (par.shape.len() - 3) | 1;
    par.lambda[j] = par.f.add(par.lambda[j], 1);
    assert!(span(&par, 0, 0, 0) != span(&par, 1, 1, 0));
}
/// Plays a half-batch and decrypts with the openings of both cosets. With noise of weight 2, a right decryption has far(rho) <= 1.
#[test]
fn both_openings_decrypt() {
    for file in ["toy1", "toy2", "toy3", "toy4", "short-codes"] {
        let par = &Params { weight: [2, 0], threshold: 64, ..Params::parse(&text(&format!("test/{file}"))).unwrap() };
        let (f, v, s, [mut p, mut q]) = (par.f, par.runs / 2, par.last_chart(), [1, 2].map(|i| Party::new(par, vec![i; 64])));
        let [mut alice, mut bob] = [(&mut p, false), (&mut q, true)].map(|(x, bob)| {
            x.open();
            (0..v as u32).map(|j| x.setup(2 * j, bob).unwrap()).collect::<Vec<_>>()
        });
        p.bits(1, &mut alice).unwrap();
        let (mut sent, mut seen) = (vec![vec![]; v], [0; 4]);
        for t in (0..par.shape.len()).rev() {
            p.round(&alice, t).unwrap();
            (0..v).for_each(|j| p.emit(&mut alice[j], t, j, &mut sent[j]).unwrap());
            (0..v).for_each(|j| q.take_commitment(t, j, &core::mem::take(&mut sent[j])).unwrap());
            for j in 0..v * (t > 0) as usize {
                q.answer(&bob[j], t, j, &mut sent[j]).unwrap();
                p.take_reply(&alice[j], t, j, &core::mem::take(&mut sent[j])).unwrap();
            }
        }
        for (j, (x, y)) in alice.iter_mut().zip(&mut bob).enumerate() {
            let (a, b, number, mut out, mut block, mut spare) = (x.bit as usize, y.bit as usize, x.number, vec![], vec![], [0; 4]);
            q.pair(y, j, &mut out).unwrap();
            for (at, x) in [(0, 1), (out.len() - 1, 128), (out.len() - par.row_bytes(s.values) - 1, 128)] {
                let full = at > 0 && s.values % 8 == 0 && s.values / 8 * par.group % 8 == 0;
                out[at] ^= x;
                assert!(full || p.take_pair(j, &out) == Err(Error::Malformed));
                out[at] ^= x;
            }
            p.take_pair(j, &out).unwrap();
            p.start_samples(x, j);
            p.samples(x, 64, &mut block).unwrap();
            let moved = |seed: u8, usage, t, z: &[u8]| {
                let ((to, signs), mut o) = (Stream::new(&vec![seed; 64], usage, t, number).mask(z.len()).unwrap(), z.to_vec());
                (0..z.len()).for_each(|i| o[to[i] as usize] = f.neg_if(signs[i], z[i]));
                o
            };
            x.z_others.clear();
            let r = [0, 1, 2, 3].map(|i| chain(&p, x, y, i).pop().unwrap());
            p.word(x, a);
            let above = || [vec![1; par.step[1].u], moved(2, 5, 1, &x.z[4 + par.step[1].s..])].concat();
            let places = if a == 0 { x.z[4..].to_vec() } else { moved(1, 6, 0, &above()) };
            Stream::new(&q.seed, 2, 0, number).symbols(f, &mut spare).unwrap();
            let own = if b == 0 { [r[0], r[1], 0, 0] } else { [0, 0, f.add(r[2], f.neg(y.x[2][2])), f.add(r[3], f.neg(y.x[3][2]))] };
            let carried = [&own[..], &[0, 1].map(|i| f.add(r[2 - 2 * b + i], spare[2 * b + i])), &moved(2, 5, 0, &places)].concat();
            let own = if b == 0 { [0, 0, f.mul(f.p / 2, y.x[2][1]), f.mul(f.p / 2, y.x[3][1])] } else { [y.x[0][1], y.x[1][1], 0, 0] };
            let signs: Vec<u8> = Stream::new(&q.seed, 3, 0, number).signs(places.len()).iter().map(|x| f.neg_if(*x, 1)).collect();
            let (made, his) = ([&own, &spare[2 - 2 * b..][..2], &signs].concat(), y.z_others.clone());
            for (string, z) in [(b, carried), (1 - b, made)] {
                let pivots = (0..48).filter(|i| out[i / 8] >> (i % 8) & 1 == 1).map(|i| z[i]);
                let fits = string != a || z[2 * a..][..2] == x.pairs(f, 0)[2 * a..][..2];
                y.z_others = z[s.r..].chunks(2).map(|x| f.add(x[0], f.mul(f.io, x[1]))).chain(pivots).collect();
                y.z_others.extend([1 - string as u8, string as u8]);
                q.read_samples(y, 64, &block).unwrap();
                assert!(q.verdict() == !fits as u8 && (fits || a != b), "{file} {j}");
            }
            assert!(y.z_others == his);
            seen[2 * a + b] += 1;
        }
        assert!(v < 12 || !seen.contains(&0));
    }
}
