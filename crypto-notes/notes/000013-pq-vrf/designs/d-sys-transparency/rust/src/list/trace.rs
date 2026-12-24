//! The circuit's evaluation on every row, which is the prover's secret working data.

use vrf_primitives::secret;

use super::Rows;
use super::circuit::{AND, Circuit, KEY, ROW, XOR};
use crate::arch::Block;
use crate::bits::Bit;

/// Each instruction runs on this many blocks, to spread the cost of decoding it.
const STRIDE: usize = 4;

type Register = [Block; STRIDE];

/// A node of the circuit, with registers in place of wires.
#[derive(Clone, Copy)]
struct Instruction {
    kind: u32,
    left: u32,
    right: u32,
    target: u32,
    keep: bool,
}

/// The values of the wires that the sumcheck reads. For a rotation they take about 1 kB a row, so
/// one trace is reused for many lists. They are erased when it is dropped.
pub struct Trace {
    program: Vec<Instruction>,
    registers: usize,
    /// For each wire, the number of kept wires before it.
    columns: Vec<usize>,
    width: usize,
    values: Vec<Register>,
}

/// The wires that the sumcheck reads: outputs, and operands of deeper gates.
fn kept(circuit: &Circuit) -> Vec<bool> {
    let mut keep = vec![false; circuit.nodes.len()];
    for i in 0..circuit.outputs.len() {
        keep[circuit.outputs[i] as usize] = true;
    }
    for wire in 0..circuit.nodes.len() {
        let node = circuit.nodes[wire];
        if node.kind >= XOR {
            keep_operand(circuit, &mut keep, wire, node.left as usize);
            keep_operand(circuit, &mut keep, wire, node.right as usize);
        }
    }
    keep
}

/// A key bit that is only added needs no column: see `weights::key_part`.
fn keep_operand(circuit: &Circuit, keep: &mut [bool], wire: usize, operand: usize) {
    let (node, source) = (circuit.nodes[wire], circuit.nodes[operand]);
    if source.depth < node.depth && !(source.kind == KEY && node.kind == XOR) {
        keep[operand] = true;
    }
}

/// For each wire, the last gate that reads it, or the wire itself.
fn last_uses(circuit: &Circuit) -> Vec<usize> {
    let mut last_use = Vec::with_capacity(circuit.nodes.len());
    for wire in 0..circuit.nodes.len() {
        last_use.push(wire);
        let node = circuit.nodes[wire];
        if node.kind >= XOR {
            last_use[node.left as usize] = wire;
            last_use[node.right as usize] = wire;
        }
    }
    last_use
}

impl Trace {
    /// Plans the evaluation. Registers are reused so that the live wires stay in the cache.
    pub fn new(circuit: &Circuit) -> Self {
        let (keep, last_use) = (kept(circuit), last_uses(circuit));
        let mut program: Vec<Instruction> = Vec::with_capacity(circuit.nodes.len());
        let (mut free, mut registers) = (Vec::new(), 0);
        let (mut columns, mut width) = (Vec::new(), 0);
        for wire in 0..circuit.nodes.len() {
            let node = circuit.nodes[wire];
            let (mut left, mut right) = (node.left, node.right);
            if node.kind >= XOR {
                left = program[node.left as usize].target;
                right = program[node.right as usize].target;
                if last_use[node.left as usize] == wire {
                    free.push(left);
                }
                if last_use[node.right as usize] == wire && node.right != node.left {
                    free.push(right);
                }
            }
            let target = match free.pop() {
                Some(register) => register,
                None => registers,
            };
            if target == registers {
                registers += 1;
            }
            program.push(Instruction {
                kind: node.kind,
                left,
                right,
                target,
                keep: keep[wire],
            });
            columns.push(width);
            if keep[wire] {
                width += 1;
            }
        }
        Self {
            program,
            registers: registers as usize,
            columns,
            width,
            values: Vec::new(),
        }
    }

    /// Runs the circuit under a key of `key_bits` bits.
    pub(super) fn evaluate(&mut self, rows: &Rows, key: &[u64], key_bits: usize) {
        let mut masks = Vec::with_capacity(key_bits + 1);
        for i in 0..key_bits {
            masks.push(Bit::of(key, i).mask());
        }
        masks.push(u64::MAX);
        let mut registers = vec![[Block::splat(0); STRIDE]; self.registers];
        self.values.clear();
        self.values.reserve(rows.blocks() / STRIDE * self.width);

        for stride in 0..rows.blocks() / STRIDE {
            for i in 0..self.program.len() {
                let instruction = self.program[i];
                let value = run(instruction, &registers, rows, STRIDE * stride, &masks);
                registers[instruction.target as usize] = value;
                if instruction.keep {
                    self.values.push(value);
                }
            }
        }
    }

    /// The position of a wire among those that are kept.
    pub(super) fn column(&self, wire: u32) -> usize {
        self.columns[wire as usize]
    }

    /// Appends some columns on one block of rows.
    #[inline]
    pub(super) fn read(&self, block: usize, columns: &[usize], out: &mut Vec<Block>) {
        let start = block / STRIDE * self.width;
        let values = &self.values[start..start + self.width];
        for i in 0..columns.len() {
            out.push(values[columns[i]][block % STRIDE]);
        }
    }

    /// Covers the whole buffer, since a short list leaves values of a longer one behind it.
    fn erase(&mut self) {
        self.values
            .resize(self.values.capacity(), Register::default());
        secret::erase(&mut self.values);
    }
}

impl Drop for Trace {
    fn drop(&mut self) {
        self.erase();
    }
}

#[inline(always)]
fn run(
    instruction: Instruction,
    registers: &[Register],
    rows: &Rows,
    first: usize,
    masks: &[u64],
) -> Register {
    let (left, right) = (instruction.left as usize, instruction.right as usize);
    if instruction.kind == XOR {
        let (a, b) = (&registers[left], &registers[right]);
        [
            a[0].xor(b[0]),
            a[1].xor(b[1]),
            a[2].xor(b[2]),
            a[3].xor(b[3]),
        ]
    } else if instruction.kind == AND {
        let (a, b) = (&registers[left], &registers[right]);
        [
            a[0].and(b[0]),
            a[1].and(b[1]),
            a[2].and(b[2]),
            a[3].and(b[3]),
        ]
    } else if instruction.kind == ROW {
        [
            rows.block(first)[left],
            rows.block(first + 1)[left],
            rows.block(first + 2)[left],
            rows.block(first + 3)[left],
        ]
    } else {
        [Block::splat(masks[left]); STRIDE]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_is_erased() {
        let mut trace = Trace {
            program: Vec::new(),
            registers: 0,
            columns: Vec::new(),
            width: 0,
            values: vec![[Block::splat(u64::MAX); STRIDE]; 5],
        };
        trace.values.truncate(2);
        trace.erase();
        let words = Vec::from_iter(trace.values.iter().flatten().map(|block| block.words()));
        assert_eq!(words, [[0; 8]; 5 * STRIDE]);
    }

    #[test]
    fn a_drop_erases() {
        let trace = Trace {
            program: Vec::new(),
            registers: 0,
            columns: Vec::new(),
            width: 0,
            values: vec![[Block::splat(u64::MAX); STRIDE]; 2],
        };
        assert!(crate::after_drop::zero(trace, |trace| &trace.values));
    }
}
