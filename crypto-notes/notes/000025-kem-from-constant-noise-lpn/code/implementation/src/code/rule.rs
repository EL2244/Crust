//! Classes of ranks, and the rule that says which tuples of classes are admissible.
//!
//! Nothing here depends on a secret. The code counts ranks from 0, where the paper counts from 1.

use super::Code;
use std::ops::Range;

/// The number of ranks in the first so many classes: 0, 1, 2, 3, 4, 6, 8, 12, 16, ...
pub fn ranks_in(classes: usize) -> usize {
    match classes {
        0 | 1 => classes,
        _ => (2 + classes % 2) << (classes / 2 - 1),
    }
}

pub fn ranks_of(class: usize) -> Range<usize> {
    ranks_in(class)..ranks_in(class + 1)
}

/// The number a: how many of the first places are used, each with its first symbol. The three
/// places rise, and `classes` has the classes of the global ranks of their symbols.
pub fn leading(places: [usize; 3], classes: [usize; 3]) -> usize {
    (0..3).take_while(|&i| places[i] == i && classes[i] == 0).count()
}

/// The 20 ways to choose three of the six places, each with the other three.
pub fn splits() -> impl Iterator<Item = ([usize; 3], [usize; 3])> {
    let members = |set: u32| {
        let places: Vec<usize> = (0..6).filter(|place| set >> place & 1 == 1).collect();
        places.try_into().unwrap()
    };
    (0..64u32).filter(|set| set.count_ones() == 3).map(move |set| (members(set), members(!set)))
}

impl Code {
    /// All triples of finite classes of global ranks.
    pub fn global_triples(&self) -> impl Iterator<Item = [usize; 3]> {
        let n = self.global_classes;
        (0..n * n * n).map(move |i| [i % n, i / n % n, i / n / n])
    }

    /// Whether the tuple (c_{a+1}, ..., c_5) is admissible. `global` is (c_{a+1}, ..., c_3).
    pub fn admissible(&self, global: &[usize], c4: usize, c5: usize) -> bool {
        const PENALTIES: [usize; 6] = [0, 37, 60, 86, 96, 96];
        let weight = |d: usize| if d < 2 { 0 } else { 38 + d + d * d * d / 4500 };

        let d_global = global.iter().map(|&c| c.max(1));
        let d = d_global.clone().max().unwrap_or(0);
        let [d4, d5] = [c4.min(c5), c4.max(c5)].map(|c| match c {
            0 => d,
            _ => d.max(c + 2 * self.high_bits),
        });
        let all = d_global.chain([d4, d5]);

        let s = c4 + c5 + global.iter().filter(|&&c| c >= 2).sum::<usize>();
        let ones = all.clone().filter(|&d| d == 1).count();
        let total = s + PENALTIES[ones] + weight(d5) + all.map(weight).sum::<usize>();
        s <= 5 || total <= self.budgets[3 - global.len()]
    }

    /// For each c_4 that can complete `global`, the number of values of c_5 that go with it.
    /// These are the lowest values, because lowering a class keeps a tuple admissible.
    pub fn completions(&self, global: &[usize]) -> Vec<usize> {
        let classes = if global.is_empty() { self.deep_classes } else { self.coset_classes };
        (0..classes)
            .map(|c4| (0..classes).take_while(|&c5| self.admissible(global, c4, c5)).count())
            .take_while(|&count| count > 0)
            .collect()
    }
}
