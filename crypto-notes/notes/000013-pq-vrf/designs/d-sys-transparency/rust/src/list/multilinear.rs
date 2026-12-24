//! Multilinear polynomials, as tables in which the first variable is the lowest bit of the index.

use crate::field::Gf128;

/// The number of variables that a table of `len` entries needs.
pub fn variables(len: usize) -> usize {
    let mut count = 0;
    while 1 << count < len {
        count += 1;
    }
    count
}

/// The interpolation weights `eq(point, i)` for every i.
pub fn eq_table(point: &[Gf128]) -> Vec<Gf128> {
    let mut table = vec![Gf128::one(); 1 << point.len()];
    for variable in 0..point.len() {
        let half = 1 << variable;
        for i in 0..half {
            let at_one = table[i].mul(point[variable]);
            table[half + i] = at_one;
            table[i] = table[i].add(at_one);
        }
    }
    table
}

/// Fixes the first variable at `t`, which halves the table.
pub fn fold(table: &mut Vec<Gf128>, t: Gf128) {
    let half = table.len() / 2;
    for i in 0..half {
        let slope = table[2 * i].add(table[2 * i + 1]);
        table[i] = table[2 * i].add(t.mul(slope));
    }
    table.truncate(half);
}
