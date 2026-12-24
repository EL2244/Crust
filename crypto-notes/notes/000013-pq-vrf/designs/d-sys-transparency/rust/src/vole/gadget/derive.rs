//! Derives the tables, as `crtmask.py` does.

use std::fmt::Write;

use super::tables::*;
use super::*;
use crate::vole::GROUPS;

const MASK_BITS: usize = 128;
const PRODUCT_BITS: usize = MASK_BITS + DELTA_BITS - 1;

fn unpack(word: u128, len: usize) -> impl Iterator<Item = bool> {
    (0..len).map(move |i| (word >> i) & 1 == 1)
}

fn pack(bits: impl Iterator<Item = bool>) -> u128 {
    bits.enumerate()
        .fold(0, |word, (i, bit)| word | (u128::from(bit) << i))
}

fn dot(a: u128, b: u128) -> bool {
    (a & b).count_ones() % 2 == 1
}

fn times(a: u128, b: u128) -> u128 {
    vrf_primitives::field::mul(a, b)
}

/// The sum of the columns whose bits are set.
fn combine(columns: &[u128], bits: u128) -> u128 {
    let chosen = columns
        .iter()
        .zip(unpack(bits, 128))
        .filter(|&(_, bit)| bit);
    chosen.fold(0, |sum, (column, _)| sum ^ column)
}

fn remainder(mut a: u32, modulus: u32) -> u32 {
    while a != 0 && a.ilog2() >= modulus.ilog2() {
        a ^= modulus << (a.ilog2() - modulus.ilog2());
    }
    a
}

/// X^exponent modulo a small polynomial.
fn power_of_x(exponent: usize, modulus: u32) -> u128 {
    let power = (0..exponent).fold(1, |power, _| remainder(power << 1, modulus));
    power.into()
}

fn is_irreducible(p: u32) -> bool {
    (2..2 << (p.ilog2() / 2)).all(|divisor| remainder(p, divisor) != 0)
}

fn moduli() -> [u32; GROUPS] {
    let mut irreducibles = (1 << GROUP_BITS..).filter(|&p| is_irreducible(p));
    std::array::from_fn(|_| irreducibles.next().unwrap())
}

/// A modulus, with linear forms f whose products `f(a)·f(b)` span multiplication modulo it.
#[derive(Clone, Copy)]
struct Place {
    modulus: u32,
    /// Whether a polynomial is reversed first, so that the residue is its top coefficients.
    at_infinity: bool,
    forms: &'static [u8],
}

/// The forms are those of d-symmetric's `forms.json`, which were found by a random search.
const PLACES: &[Place] = &[
    Place::finite(0x20, &[1, 4, 7, 8, 9, 10, 11, 12, 14, 28, 29]),
    Place::finite(0x33, &[1, 2, 4, 8, 12, 14, 23, 25, 29, 30, 31]),
    Place::infinite(0x20, &[1, 4, 7, 8, 9, 10, 11, 12, 14, 28, 29]),
    Place::finite(0x07, &[1, 2, 3]),
    Place::finite(0x0b, &[1, 2, 3, 4, 5, 6]),
    Place::finite(0x0d, &[1, 2, 3, 4, 5, 6]),
    Place::finite(0x13, &[1, 12, 13, 2, 5, 7, 3, 9, 10]),
    Place::finite(0x19, &[1, 6, 7, 2, 13, 15, 3, 11, 8]),
    Place::finite(0x1f, &[1, 10, 11, 2, 14, 12, 3, 4, 7]),
    Place::finite(0x25, &[3, 4, 5, 6, 10, 11, 12, 14, 17, 21, 28, 29, 30]),
    Place::finite(0x29, &[3, 5, 7, 13, 16, 17, 19, 20, 21, 24, 25, 26, 31]),
    Place::finite(0x2f, &[2, 3, 4, 5, 6, 12, 13, 15, 17, 22, 26, 27, 31]),
    Place::finite(0x37, &[6, 9, 10, 13, 17, 18, 19, 20, 22, 23, 25, 26, 27]),
    Place::finite(0x3b, &[2, 3, 4, 8, 11, 13, 20, 22, 24, 26, 27, 30, 31]),
    Place::finite(0x3d, &[3, 4, 5, 8, 16, 17, 19, 21, 23, 25, 26, 30, 31]),
    Place::finite(
        0x43,
        &[3, 29, 30, 6, 21, 19, 23, 32, 55, 25, 56, 33, 28, 48, 44],
    ),
    Place::finite(
        0x49,
        &[12, 41, 37, 13, 33, 44, 21, 58, 47, 23, 42, 61, 29, 51, 46],
    ),
    Place::finite(
        0x57,
        &[7, 24, 31, 22, 46, 56, 23, 60, 43, 26, 40, 50, 27, 58, 33],
    ),
    Place::finite(
        0x5b,
        &[2, 41, 43, 3, 49, 50, 4, 19, 23, 5, 11, 14, 31, 59, 36],
    ),
    Place::finite(
        0x61,
        &[1, 58, 59, 4, 40, 44, 6, 28, 26, 9, 43, 34, 12, 57, 53],
    ),
    Place::finite(
        0x67,
        &[3, 44, 47, 6, 25, 31, 7, 15, 8, 10, 61, 55, 29, 60, 33],
    ),
    Place::finite(
        0x6d,
        &[2, 25, 27, 4, 63, 59, 5, 51, 54, 18, 60, 46, 19, 48, 35],
    ),
    Place::finite(
        0x73,
        &[1, 52, 53, 3, 40, 43, 6, 36, 34, 8, 49, 57, 24, 38, 62],
    ),
    Place::finite(
        0x75,
        &[13, 60, 49, 23, 33, 54, 25, 48, 41, 27, 57, 34, 28, 35, 63],
    ),
    Place::finite(
        0x1f9,
        &[
            6, 60, 58, 21, 156, 137, 45, 142, 163, 51, 86, 101, 55, 126, 73, 88, 131, 219, 121,
            255, 134, 125, 215, 170,
        ],
    ),
];

impl Place {
    const fn finite(modulus: u32, forms: &'static [u8]) -> Self {
        Self {
            modulus,
            at_infinity: false,
            forms,
        }
    }

    const fn infinite(modulus: u32, forms: &'static [u8]) -> Self {
        Self {
            modulus,
            at_infinity: true,
            forms,
        }
    }

    fn degree(self) -> usize {
        self.modulus.ilog2() as usize
    }

    /// The residue of X^i, as a polynomial with `len` coefficients.
    fn residue(self, i: usize, len: usize) -> u128 {
        let exponent = if self.at_infinity { len - 1 - i } else { i };
        power_of_x(exponent, self.modulus)
    }

    /// Turns a form on residues into a form on polynomials with `len` coefficients.
    fn pull_back(self, form: u8, len: usize) -> u128 {
        pack((0..len).map(|i| dot(form.into(), self.residue(i, len))))
    }

    /// The weights of this place's products, given what each bit of its residue contributes to uΔ.
    fn weights(self, residue_weights: &[u128]) -> Vec<u128> {
        // By bilinearity, it is enough that the weights are right on every pair (X^i, X^j).
        let n = self.degree();
        let pairs = (0..n).flat_map(|i| (0..=i).map(move |j| (i, j)));
        let equations = pairs.map(|(i, j)| {
            let products = self.forms.iter().map(|f| (f >> i) & (f >> j) & 1 == 1);
            let residue = power_of_x(i + j, self.modulus);
            (products.collect(), combine(residue_weights, residue))
        });
        solve(equations.collect())
    }
}

/// The columns of the map from the residues of a polynomial to its image in the field. The
/// polynomial has `len` coefficients, and the degrees of the places add up to `len`.
fn chinese_remainders(places: &[Place], len: usize) -> Vec<u128> {
    let powers = std::iter::successors(Some(1), |&power| Some(times(power, 2)));
    let equations = (0..len).zip(powers).map(|(i, power)| {
        let bits = |place: &Place| unpack(place.residue(i, len), place.degree());
        (places.iter().flat_map(bits).collect(), power)
    });
    solve(equations.collect())
}

/// Gauss–Jordan elimination, for equations with binary coefficients and exactly one solution.
fn solve(mut equations: Vec<(Vec<bool>, u128)>) -> Vec<u128> {
    let unknowns = equations[0].0.len();
    for column in 0..unknowns {
        let pivot = (column..equations.len()).find(|&row| equations[row].0[column]);
        equations.swap(column, pivot.expect("the system has full rank"));
        let (pivot_coefficients, pivot_value) = equations[column].clone();
        for (row, (coefficients, value)) in equations.iter_mut().enumerate() {
            if row != column && coefficients[column] {
                for (a, b) in coefficients.iter_mut().zip(&pivot_coefficients) {
                    *a ^= b;
                }
                *value ^= pivot_value;
            }
        }
    }
    equations[..unknowns].iter().map(|e| e.1).collect()
}

/// The text of `tables.rs`.
fn tables() -> String {
    let groups = moduli().map(|p| Place::finite(p, &[]));
    let lift = chinese_remainders(&groups, DELTA_BITS);
    let weights = chinese_remainders(&[&groups, PLACES].concat(), PRODUCT_BITS);
    let (residue_weights, mut rest) = weights.split_at(DELTA_BITS);
    let (mut mask_forms, mut delta_forms, mut product_weights) = (vec![], vec![], vec![]);
    for place in PLACES {
        let own;
        (own, rest) = rest.split_at(place.degree());
        product_weights.extend(place.weights(own));
        for &form in place.forms {
            let on_delta = place.pull_back(form, DELTA_BITS);
            mask_forms.push(place.pull_back(form, MASK_BITS));
            delta_forms.push(pack(lift.iter().map(|&column| dot(on_delta, column))));
        }
    }
    let all = moduli().iter().fold(1, |all, &p| times(all, p.into()));
    let spare: Vec<u128> = (0..SPARE_BITS).map(|i| all << i).collect();

    let list = |values: &[u128], indent: &str| {
        let lines = values.iter().map(|x| format!("{indent}    {x:#034x},\n"));
        format!("[\n{}{indent}]", lines.collect::<String>())
    };
    let mut text = String::from("//! Written by the test `write_tables` in `derive.rs`.\n");
    for (name, values) in [
        ("LIFT", &lift),
        ("SPARE", &spare),
        ("MASK_FORMS", &mask_forms),
        ("DELTA_FORMS", &delta_forms),
        ("PRODUCT_WEIGHTS", &product_weights),
    ] {
        let (len, values) = (values.len(), list(values, ""));
        write!(text, "\npub static {name}: [u128; {len}] = {values};\n").unwrap();
    }
    text += "\n/// For each group, what X^k in its residue contributes.\n";
    text += "pub static RESIDUE_WEIGHTS: [[u128; 21]; 11] = [\n";
    for (own, p) in residue_weights.chunks(GROUP_BITS).zip(moduli()) {
        let row: Vec<u128> = (0..21).map(|k| combine(own, power_of_x(k, p))).collect();
        writeln!(text, "    {},", list(&row, "    ")).unwrap();
    }
    text + "];\n"
}

#[test]
fn the_tables_are_the_derived_ones() {
    assert!(tables() == include_str!("tables.rs"));
}

#[test]
#[ignore = "rewrites a source file"]
fn write_tables() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/vole/gadget/tables.rs");
    std::fs::write(path, tables()).unwrap();
}

/// The identity is bilinear, so checking every pair of monomials proves it.
#[test]
fn recombines_every_product() {
    let residues = |exponent| {
        let residue = |p| unpack(power_of_x(exponent, p), GROUP_BITS);
        pack(moduli().into_iter().flat_map(residue))
    };
    let residues: Vec<u128> = (0..MASK_BITS).map(residues).collect();
    for j in 0..DELTA_BITS {
        assert_eq!(lift(residues[j]), Gf128::new(1 << j));
        for i in 0..MASK_BITS {
            let mut sum = 0;
            for bit in (0..DELTA_BITS).filter(|bit| (residues[j] >> bit) & 1 == 1) {
                let group = bit / GROUP_BITS;
                let weights = &RESIDUE_WEIGHTS[group][bit % GROUP_BITS..][..GROUP_BITS];
                sum ^= combine(weights, residues[i] >> (GROUP_BITS * group));
            }
            for e in 0..PRODUCTS {
                if (MASK_FORMS[e] >> i) & 1 == 1 && dot(DELTA_FORMS[e], residues[j]) {
                    sum ^= PRODUCT_WEIGHTS[e];
                }
            }
            assert_eq!(sum, times(1 << i, 1 << j));
        }
    }
}
