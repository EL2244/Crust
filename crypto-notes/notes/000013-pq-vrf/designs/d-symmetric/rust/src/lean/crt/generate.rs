//! Computes the tables. `WRITE_TABLES=1 cargo test tables` writes `tables.rs`.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::{env, fs, iter};

use super::{PRODUCTS, Params};
use crate::lean::params::TreeShape;
use crate::primitives::bits::{bit, combine, inner_product};
use crate::primitives::field::Gf128;

struct Crt {
    lift: Vec<u128>,
    modulus: u128,
    tree_weights: Vec<Vec<u128>>,
    products: Vec<Product>,
}

struct Product {
    f: u128,
    g: u128,
    weight: u128,
}

fn trees(params: Params) -> impl Iterator<Item = TreeShape> {
    (0..params.tree_count()).map(move |index| params.tree(index))
}

/// Packs at most 128 bits into a word.
fn pack(bits: impl IntoIterator<Item = bool>) -> u128 {
    (0..)
        .zip(bits)
        .fold(0, |word, (i, bit)| word | (u128::from(bit) << i))
}

impl Crt {
    fn new(params: Params) -> Self {
        let b = params.challenge_bits();
        let moduli = tree_moduli(params);
        let at_trees = concatenate(moduli.iter().map(|&p| (p, p.powers(127 + b))));
        let at_places = concatenate(
            PLACES
                .iter()
                .map(|place| (place.modulus, place.residues(127 + b))),
        );
        let powers_in_k = iter::successors(Some(Gf128::ONE), |&x| Some(x * Gf128::new(2)));

        // Both remaindering maps are fixed by their values at the residues of each power of X.
        let lift = LinearMap::interpolate((0..b).map(|i| ([at_trees[i], 0], 1 << i)));
        let lift: Vec<_> = (0..b).map(|i| lift.apply([1 << i, 0])).collect();
        let residues = iter::zip(at_trees, at_places).map(<[u128; 2]>::from);
        let recombine = LinearMap::interpolate(residues.zip(powers_in_k.map(Gf128::bits)));

        let tree_weights = iter::zip(trees(params), &moduli)
            .map(|(tree, modulus)| {
                let weight = |residue: u128| recombine.apply([residue << tree.first_bit, 0]);
                modulus
                    .powers(2 * tree.depth - 1)
                    .into_iter()
                    .map(weight)
                    .collect()
            })
            .collect();

        let mut products = Vec::with_capacity(PRODUCTS);
        let mut offset = 0;
        for place in &PLACES {
            let (of_mask, of_delta) = (place.residues(128), place.residues(b));
            for (&form, residue) in iter::zip(place.forms, place.product_residues()) {
                let pull_back =
                    |residues: &[u128]| pack(residues.iter().map(|&r| inner_product(form, r)));
                let on_delta = pull_back(&of_delta);
                products.push(Product {
                    f: pull_back(&of_mask),
                    g: pack(lift.iter().map(|&x| inner_product(on_delta, x))),
                    weight: recombine.apply([0, residue << offset]),
                });
            }
            offset += place.modulus.degree();
        }

        let modulus = moduli
            .iter()
            .fold(Gf128::ONE, |product, p| product * Gf128::new(p.0))
            .bits();
        Self {
            lift,
            modulus,
            tree_weights,
            products,
        }
    }
}

/// Gives each tree the least unused irreducible polynomial whose degree is its depth.
fn tree_moduli(params: Params) -> Vec<Modulus> {
    let mut moduli = Vec::new();
    for tree in trees(params) {
        let mut candidates = (1 << tree.depth..2 << tree.depth).map(Modulus);
        let unused = candidates.find(|p| !moduli.contains(p) && p.is_irreducible());
        moduli.push(unused.expect("each depth has more irreducible polynomials than trees"));
    }
    moduli
}

/// Joins the lists of residues at several moduli into one list of bit strings.
fn concatenate(lists: impl Iterator<Item = (Modulus, Vec<u128>)>) -> Vec<u128> {
    let (mut joined, mut offset) = (Vec::new(), 0);
    for (modulus, residues) in lists {
        joined.resize(residues.len(), 0);
        for (string, residue) in iter::zip(&mut joined, residues) {
            *string |= residue << offset;
        }
        offset += modulus.degree();
    }
    joined
}

/// A polynomial over F_2 of positive degree.
#[derive(Clone, Copy, PartialEq)]
struct Modulus(u128);

impl Modulus {
    fn degree(self) -> usize {
        self.0.ilog2() as usize
    }

    fn reduce(self, mut a: u128) -> u128 {
        while a >> self.degree() != 0 {
            a ^= self.0 << (a.ilog2() - self.0.ilog2());
        }
        a
    }

    fn is_irreducible(self) -> bool {
        (2..2 << (self.degree() / 2)).all(|divisor| Self(divisor).reduce(self.0) != 0)
    }

    /// The residues of the first `count` powers of X.
    fn powers(self, count: usize) -> Vec<u128> {
        iter::successors(Some(1), |x| Some(self.reduce(x << 1)))
            .take(count)
            .collect()
    }
}

/// A small modulus, with a symmetric bilinear algorithm for multiplying there.
struct Place {
    modulus: Modulus,
    /// Whether polynomials are reversed first, so that the residue is their top coefficients.
    at_infinity: bool,
    /// Linear forms φ such that `a·b` is linear in the products `φ(a)·φ(b)`.
    forms: &'static [u128],
}

impl Place {
    const fn new(modulus: u128, forms: &'static [u128]) -> Self {
        Self {
            modulus: Modulus(modulus),
            at_infinity: false,
            forms,
        }
    }

    /// The residue of each monomial of a polynomial with `len` coefficients.
    fn residues(&self, len: usize) -> Vec<u128> {
        let mut residues = self.modulus.powers(len);
        if self.at_infinity {
            residues.reverse();
        }
        residues
    }

    /// What each product `φ(a)·φ(b)` contributes to the residue of `a·b`.
    fn product_residues(&self) -> Vec<u128> {
        // A bilinear form is held as its n × n matrix.
        let n = self.modulus.degree();
        let entries = || (0..n * n).map(|entry| (entry / n, entry % n));
        let squares = self
            .forms
            .iter()
            .map(|&form| pack(entries().map(|(i, j)| bit(form, i) & bit(form, j))));
        let decompose =
            LinearMap::interpolate(squares.enumerate().map(|(e, square)| ([square, 0], 1 << e)));

        let powers = self.modulus.powers(2 * n - 1);
        let products_by_coefficient: Vec<_> = (0..n)
            .map(|t| decompose.apply([pack(entries().map(|(i, j)| bit(powers[i + j], t))), 0]))
            .collect();
        (0..self.forms.len())
            .map(|e| pack(products_by_coefficient.iter().map(|&used| bit(used, e))))
            .collect()
    }
}

/// X^5, (X + 1)^5, the top five coefficients, every irreducible polynomial of degree 2 to 6, and one
/// of degree 8. The forms were found by a random search, and are copied from `forms.json`.
#[rustfmt::skip]
const PLACES: [Place; 25] = [
    AT_ZERO,
    Place::new(0b110011, &[1, 2, 4, 8, 12, 14, 23, 25, 29, 30, 31]),
    Place { at_infinity: true, ..AT_ZERO },
    Place::new(0b111, &[1, 2, 3]),
    Place::new(0b1011, &[1, 2, 3, 4, 5, 6]),
    Place::new(0b1101, &[1, 2, 3, 4, 5, 6]),
    Place::new(0b10011, &[1, 12, 13, 2, 5, 7, 3, 9, 10]),
    Place::new(0b11001, &[1, 6, 7, 2, 13, 15, 3, 11, 8]),
    Place::new(0b11111, &[1, 10, 11, 2, 14, 12, 3, 4, 7]),
    Place::new(0b100101, &[3, 4, 5, 6, 10, 11, 12, 14, 17, 21, 28, 29, 30]),
    Place::new(0b101001, &[3, 5, 7, 13, 16, 17, 19, 20, 21, 24, 25, 26, 31]),
    Place::new(0b101111, &[2, 3, 4, 5, 6, 12, 13, 15, 17, 22, 26, 27, 31]),
    Place::new(0b110111, &[6, 9, 10, 13, 17, 18, 19, 20, 22, 23, 25, 26, 27]),
    Place::new(0b111011, &[2, 3, 4, 8, 11, 13, 20, 22, 24, 26, 27, 30, 31]),
    Place::new(0b111101, &[3, 4, 5, 8, 16, 17, 19, 21, 23, 25, 26, 30, 31]),
    Place::new(0b1000011, &[3, 29, 30, 6, 21, 19, 23, 32, 55, 25, 56, 33, 28, 48, 44]),
    Place::new(0b1001001, &[12, 41, 37, 13, 33, 44, 21, 58, 47, 23, 42, 61, 29, 51, 46]),
    Place::new(0b1010111, &[7, 24, 31, 22, 46, 56, 23, 60, 43, 26, 40, 50, 27, 58, 33]),
    Place::new(0b1011011, &[2, 41, 43, 3, 49, 50, 4, 19, 23, 5, 11, 14, 31, 59, 36]),
    Place::new(0b1100001, &[1, 58, 59, 4, 40, 44, 6, 28, 26, 9, 43, 34, 12, 57, 53]),
    Place::new(0b1100111, &[3, 44, 47, 6, 25, 31, 7, 15, 8, 10, 61, 55, 29, 60, 33]),
    Place::new(0b1101101, &[2, 25, 27, 4, 63, 59, 5, 51, 54, 18, 60, 46, 19, 48, 35]),
    Place::new(0b1110011, &[1, 52, 53, 3, 40, 43, 6, 36, 34, 8, 49, 57, 24, 38, 62]),
    Place::new(0b1110101, &[13, 60, 49, 23, 33, 54, 25, 48, 41, 27, 57, 34, 28, 35, 63]),
    Place::new(0b111111001, &[
        6, 60, 58, 21, 156, 137, 45, 142, 163, 51, 86, 101,
        55, 126, 73, 88, 131, 219, 121, 255, 134, 125, 215, 170,
    ]),
];
const AT_ZERO: Place = Place::new(0b100000, &[1, 4, 7, 8, 9, 10, 11, 12, 14, 28, 29]);

/// A linear map over F_2 from a subspace of 256-bit strings to 128-bit strings. It holds pairs of an
/// input and its image in echelon form, by the input's first set bit.
struct LinearMap(BTreeMap<u32, ([u128; 2], u128)>);

impl LinearMap {
    /// The map with the given images at linearly independent inputs.
    fn interpolate(pairs: impl Iterator<Item = ([u128; 2], u128)>) -> Self {
        let mut map = Self(BTreeMap::new());
        for (input, image) in pairs {
            let (rest, known) = map.eliminate(input);
            assert_ne!(rest, [0, 0], "the inputs must be independent");
            map.0.insert(Self::pivot(rest), (rest, image ^ known));
        }
        map
    }

    fn apply(&self, input: [u128; 2]) -> u128 {
        let (rest, image) = self.eliminate(input);
        assert_eq!(rest, [0, 0], "the input must be in the map's domain");
        image
    }

    /// Subtracts known inputs for as long as possible. Returns what is left, and their image.
    fn eliminate(&self, mut input: [u128; 2]) -> ([u128; 2], u128) {
        let mut image = 0;
        while let Some((known, known_image)) = self.0.get(&Self::pivot(input)) {
            input = [input[0] ^ known[0], input[1] ^ known[1]];
            image ^= known_image;
        }
        (input, image)
    }

    fn pivot([low, high]: [u128; 2]) -> u32 {
        if low == 0 {
            128 + high.trailing_zeros()
        } else {
            low.trailing_zeros()
        }
    }
}

/// The identity in the head of the parent module is bilinear, so checking it on two bases proves it.
#[test]
fn recombines_every_product() {
    for params in Params::ALL {
        let crt = Crt::new(params);
        assert_eq!(crt.products.len(), PRODUCTS);
        for (tree, modulus) in trees(params).zip(tree_moduli(params)) {
            for (t, r) in (tree.first_bit..).take(tree.depth).enumerate() {
                for (i, residue) in modulus.powers(128).into_iter().enumerate() {
                    let from_trees = combine(&crt.tree_weights[tree.index], residue << t);
                    let used = crt.products.iter().filter(|p| bit(p.f, i) & bit(p.g, r));
                    assert_eq!(
                        used.fold(from_trees, |sum, p| sum ^ p.weight),
                        (Gf128::new(1 << i) * Gf128::new(crt.lift[r])).bits()
                    );
                }
            }
        }
    }
}

#[test]
fn tables_are_generated() {
    let mut text = String::from("//! Written by `generate.rs`. Do not edit.\n");
    let mut table = |name: &str, words: Vec<u128>| {
        writeln!(text, "\npub const {name}: [u128; {}] = [", words.len()).unwrap();
        for line in words.chunks(2) {
            let line: Vec<_> = line.iter().map(|word| format!("{word:#034x},")).collect();
            writeln!(text, "    {}", line.join(" ")).unwrap();
        }
        writeln!(text, "];").unwrap();
    };
    let column = |crt: &Crt, pick: fn(&Product) -> u128| crt.products.iter().map(pick).collect();
    table("MASK_FORMS", column(&Crt::new(Params::Fast), |p| p.f));
    let mut moduli = String::new();
    for params in Params::ALL {
        let (name, crt) = (format!("{params:?}").to_uppercase(), Crt::new(params));
        table(&format!("{name}_CHALLENGE_FORMS"), column(&crt, |p| p.g));
        table(
            &format!("{name}_PRODUCT_WEIGHTS"),
            column(&crt, |p| p.weight),
        );
        table(&format!("{name}_TREE_WEIGHTS"), crt.tree_weights.concat());
        table(&format!("{name}_LIFT"), crt.lift);
        writeln!(
            moduli,
            "pub const {name}_MODULUS: u128 = {:#034x};",
            crt.modulus
        )
        .unwrap();
    }
    let text = text + "\n" + &moduli;
    if env::var_os("WRITE_TABLES").is_some() {
        fs::write(
            concat!(env!("CARGO_MANIFEST_DIR"), "/src/lean/crt/tables.rs"),
            &text,
        )
        .unwrap();
    } else {
        assert!(text == include_str!("tables.rs"));
    }
}
