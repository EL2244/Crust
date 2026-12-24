//! The derivation of the tables. This prints them again:
//!
//! ```text
//! cargo test -q print_tables -- --ignored --nocapture
//! ```

use std::iter::successors;

use super::*;
use crate::params::{CHALLENGE_BITS, INDEX_BITS};
use crate::primitives::bits::{Bits, apply_form};
use crate::primitives::field::Gf128;

/// X^5, (X + 1)^5, the top five coefficients, all irreducibles of degrees 2 to 6,
/// and one of degree 8. The forms are those of `d-symmetric/forms.json`, which
/// came from a random search and are part of the proof's format.
#[rustfmt::skip]
const PLACES: [Place; 25] = [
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
    Place::finite(0x43, &[3, 29, 30, 6, 21, 19, 23, 32, 55, 25, 56, 33, 28, 48, 44]),
    Place::finite(0x49, &[12, 41, 37, 13, 33, 44, 21, 58, 47, 23, 42, 61, 29, 51, 46]),
    Place::finite(0x57, &[7, 24, 31, 22, 46, 56, 23, 60, 43, 26, 40, 50, 27, 58, 33]),
    Place::finite(0x5b, &[2, 41, 43, 3, 49, 50, 4, 19, 23, 5, 11, 14, 31, 59, 36]),
    Place::finite(0x61, &[1, 58, 59, 4, 40, 44, 6, 28, 26, 9, 43, 34, 12, 57, 53]),
    Place::finite(0x67, &[3, 44, 47, 6, 25, 31, 7, 15, 8, 10, 61, 55, 29, 60, 33]),
    Place::finite(0x6d, &[2, 25, 27, 4, 63, 59, 5, 51, 54, 18, 60, 46, 19, 48, 35]),
    Place::finite(0x73, &[1, 52, 53, 3, 40, 43, 6, 36, 34, 8, 49, 57, 24, 38, 62]),
    Place::finite(0x75, &[13, 60, 49, 23, 33, 54, 25, 48, 41, 27, 57, 34, 28, 35, 63]),
    Place::finite(0x1f9, &[
        6, 60, 58, 21, 156, 137, 45, 142, 163, 51, 86, 101,
        55, 126, 73, 88, 131, 219, 121, 255, 134, 125, 215, 170,
    ]),
];

struct Gadget {
    lift: Vec<Gf128>,
    modulus: Gf128,
    residue_weights: Vec<Gf128>,
    mask_forms: Vec<u128>,
    challenge_forms: Vec<u128>,
    product_weights: Vec<Gf128>,
}

impl Gadget {
    fn derive() -> Self {
        let groups = MODULI.map(|modulus| Place::finite(modulus, &[]));
        let weights = remaindering_map(&[&groups[..], &PLACES].concat());
        let (residue_weights, mut rest) = weights.split_at(CHALLENGE_BITS);
        let mut gadget = Self {
            lift: remaindering_map(&groups),
            modulus: MODULI
                .iter()
                .fold(Gf128::ONE, |product, &p| product * Gf128(p.into())),
            residue_weights: residue_weights.to_vec(),
            mask_forms: Vec::new(),
            challenge_forms: Vec::new(),
            product_weights: Vec::new(),
        };
        for place in &PLACES {
            let (of_mask, of_challenge) = (place.residues(128), place.residues(CHALLENGE_BITS));
            for &form in place.forms {
                gadget.mask_forms.push(pull_back(form, &of_mask));
                gadget.challenge_forms.push(pull_back(
                    pull_back(form, &of_challenge),
                    &numbers(&gadget.lift),
                ));
            }
            let weights;
            (weights, rest) = rest.split_at(place.degree());
            gadget
                .product_weights
                .extend(place.product_weights(weights));
        }
        gadget
    }
}

/// A modulus, with linear forms f whose products f(a) f(b) span the bits of ab.
#[derive(Clone, Copy)]
struct Place {
    modulus: u64,
    /// Whether polynomials are reversed before they are reduced.
    at_infinity: bool,
    forms: &'static [u128],
}

impl Place {
    const fn finite(modulus: u64, forms: &'static [u128]) -> Self {
        Self {
            modulus,
            at_infinity: false,
            forms,
        }
    }

    const fn infinite(modulus: u64, forms: &'static [u128]) -> Self {
        Self {
            modulus,
            at_infinity: true,
            forms,
        }
    }

    fn degree(&self) -> usize {
        self.modulus.ilog2() as usize
    }

    /// The residue of each monomial of a polynomial with `len` coefficients.
    fn residues(&self, len: usize) -> Vec<u64> {
        let times_x = |&r: &u64| Some((r << 1).min((r << 1) ^ self.modulus));
        let mut residues: Vec<_> = successors(Some(1), times_x).take(len).collect();
        if self.at_infinity {
            residues.reverse();
        }
        residues
    }

    /// Rewrites a linear map of the residue ab as one of the products f(a) f(b).
    fn product_weights(&self, weights: &[Gf128]) -> Vec<Gf128> {
        let n = self.degree();
        let monomials = Self::finite(self.modulus, &[]).residues(2 * n);
        let mut equations = Vec::new();
        for i in 0..n {
            for j in 0..=i {
                let products = self
                    .forms
                    .iter()
                    .map(|form| ((form >> i) & (form >> j) & 1) as u64);
                let value = Gf128::subset_sum(&numbers(weights), monomials[i + j].into());
                equations.push((collect(products), value));
            }
        }
        solve(equations, self.forms.len())
    }
}

/// The map from a polynomial's residues at `places` to that polynomial in K.
fn remaindering_map(places: &[Place]) -> Vec<Gf128> {
    let len = places.iter().map(Place::degree).sum();
    let tables: Vec<_> = places
        .iter()
        .map(|place| (place.residues(len), place.degree()))
        .collect();
    let residues = (0..len).map(|i| {
        collect(
            tables
                .iter()
                .flat_map(|(table, degree)| split(table[i], *degree)),
        )
    });
    let monomials = successors(Some(Gf128::ONE), |&power| Some(power * Gf128(2)));
    solve(residues.zip(monomials).collect(), len)
}

/// Finds a linear map from F_2^dimension to K, given its values on a spanning set.
fn solve(mut equations: Vec<(Bits<4>, Gf128)>, dimension: usize) -> Vec<Gf128> {
    for column in 0..dimension {
        let pivot = (column..equations.len()).find(|&row| equations[row].0.get(column) == 1);
        equations.swap(
            column,
            pivot.expect("the constants give equations of full rank"),
        );
        let (pivot_input, pivot_value) = equations[column];
        for (row, (input, value)) in equations.iter_mut().enumerate() {
            if row != column && input.get(column) == 1 {
                input.xor_assign(&pivot_input);
                *value += pivot_value;
            }
        }
    }
    equations[..dimension]
        .iter()
        .map(|&(_, value)| value)
        .collect()
}

/// Composes a linear form with a linear map.
fn pull_back(form: u128, map: &[impl Copy + Into<u128>]) -> u128 {
    map.iter().rfold(0, |sum, &column| {
        (sum << 1) | u128::from(apply_form(form, column.into()))
    })
}

fn numbers(elements: &[Gf128]) -> Vec<u128> {
    elements.iter().map(|element| element.0).collect()
}

/// The low `len` bits of a word.
fn split(word: u64, len: usize) -> impl Iterator<Item = u64> {
    (0..len).map(move |i| (word >> i) & 1)
}

fn collect(bits: impl Iterator<Item = u64>) -> Bits<4> {
    let mut string = Bits::zero();
    bits.enumerate().for_each(|(i, bit)| string.put(i, 1, bit));
    string
}

/// The tables, with their names, lengths and descriptions.
#[rustfmt::skip]
fn derived() -> [(&'static str, &'static str, &'static str, Vec<u128>); 5] {
    let gadget = Gadget::derive();
    assert_eq!(gadget.modulus.0, MODULUS);
    [
        ("LIFT", "CHALLENGE_BITS", "Chinese remaindering, from residues modulo the p_i to degree below b.", numbers(&gadget.lift)),
        ("RESIDUE_WEIGHTS", "CHALLENGE_BITS", "The map from the residues of uΔ modulo the p_i to their share of uΔ.", numbers(&gadget.residue_weights)),
        ("MASK_FORMS", "PRODUCTS", "The forms f_e.", gadget.mask_forms),
        ("CHALLENGE_FORMS", "PRODUCTS", "The forms g_e, on the residues of Δ rather than its coefficients.", gadget.challenge_forms),
        ("PRODUCT_WEIGHTS", "PRODUCTS", "The elements W_e.", numbers(&gadget.product_weights)),
    ]
}

#[test]
fn the_tables_are_those_derived() {
    let tables: [&[u128]; 5] = [
        &LIFT,
        &RESIDUE_WEIGHTS,
        &MASK_FORMS,
        &CHALLENGE_FORMS,
        &PRODUCT_WEIGHTS,
    ];
    assert_eq!(derived().map(|table| table.3), tables);
}

#[test]
#[ignore = "prints tables.rs"]
fn print_tables() {
    println!("//! The tables that `derive.rs` derives.\n");
    println!("use crate::params::{{CHALLENGE_BITS, PRODUCTS}};");
    for (name, len, description, values) in derived() {
        println!("\n/// {description}\n#[rustfmt::skip]\npub static {name}: [u128; {len}] = [");
        for pair in values.chunks(2) {
            let pair: Vec<_> = pair.iter().map(|x| format!("{x:#034x},")).collect();
            println!("    {}", pair.join(" "));
        }
        println!("];");
    }
}

/// The identity is bilinear, so checking it on monomials proves it.
#[test]
fn the_identity_holds() {
    let tables = MODULI.map(|modulus| Place::finite(modulus, &[]).residues(256));
    let residues = |k: usize| {
        let shifted = |(i, table): (usize, &Vec<u64>)| u128::from(table[k]) << (i * INDEX_BITS);
        tables.iter().enumerate().map(shifted).sum::<u128>()
    };
    for j in 0..CHALLENGE_BITS {
        let delta = Gf128(1 << j);
        assert_eq!(Gf128::subset_sum(&LIFT, residues(j)), delta);
        for i in 0..128 {
            let mut sum = Gf128::subset_sum(&RESIDUE_WEIGHTS, residues(i + j));
            for (e, &weight) in PRODUCT_WEIGHTS.iter().enumerate() {
                let f = apply_form(MASK_FORMS[e], 1 << i);
                let g = apply_form(CHALLENGE_FORMS[e], residues(j));
                sum += Gf128(weight).times_bit(f & g);
            }
            assert_eq!(sum, Gf128(1 << i) * delta);
        }
    }
}
