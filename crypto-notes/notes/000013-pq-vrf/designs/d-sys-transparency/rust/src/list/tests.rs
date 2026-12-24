//! Compares the bare sumcheck with `prover.c`, on a random circuit with uneven layers.

use super::*;
use crate::field::Gf128;
use crate::hash::test_word;
use crate::vectors;
use crate::vole::Sender;

fn numbers(name: &str) -> Vec<usize> {
    let bytes = vectors::read("sumcheck.txt", name);
    let (pairs, _) = bytes.as_chunks();
    pairs
        .iter()
        .map(|&pair| u16::from_le_bytes(pair).into())
        .collect()
}

#[test]
fn messages_match_the_c() {
    let mut builder = Builder::new(64, 8);
    let mut wires = wires(0, 64 + 8 + 1);
    for &[kind, a, b] in numbers("gates").as_chunks().0 {
        let gate = if kind == 2 {
            Builder::xor
        } else {
            Builder::and
        };
        wires.push(gate(&mut builder, wires[a], wires[b]));
    }
    let circuit = builder.finish(numbers("outputs").into_iter().map(|i| wires[i]).collect());
    let mut trace = Trace::new(&circuit);

    for log_rows in [16, 15] {
        let rows = Vec::from_iter((0..1 << log_rows).map(|i| [test_word("row", i)]));
        let rows = Rows::new(log_rows, &rows);
        let expected = vectors::read("sumcheck.txt", &format!("messages.{log_rows}"));
        let element = |&bytes| Gf128::new(u128::from_le_bytes(bytes));
        let expected: Vec<Gf128> = expected.as_chunks().0.iter().map(element).collect();

        let mut sender = Sender::new([0; 32], vec![Gf128::zero(); expected.len()]);
        prove(&circuit, &mut trace, &rows, &[0xb2], &mut sender);
        assert_eq!(sender.sent, expected);
    }
}
