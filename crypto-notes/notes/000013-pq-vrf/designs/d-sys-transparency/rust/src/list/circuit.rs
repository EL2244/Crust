//! Boolean circuits over public row bits and secret key bits.

use crate::hash::{self, Digest};

/// The output of one node, by the node's number. The row's bits come first, then the key's bits,
/// then the constant 1.
pub type Wire = u32;

/// The kinds of node, as they are hashed.
pub const ROW: u32 = 0;
pub const KEY: u32 = 1;
pub const XOR: u32 = 2;
pub const AND: u32 = 3;

#[derive(Clone, Copy)]
pub struct Node {
    pub kind: u32,
    /// The number of a bit of the row or the key, or the lower operand of a gate. The last bit of
    /// the key is the constant 1.
    pub left: u32,
    /// The higher operand of a gate.
    pub right: u32,
    /// The greatest number of AND gates on a path to this node.
    pub depth: u32,
}

/// The gates of one depth, in the order in which they were made.
pub struct Layer {
    pub ands: Vec<Wire>,
    pub xors: Vec<Wire>,
}

/// A circuit, which *accepts* a row if all its outputs are zero.
pub struct Circuit {
    pub(super) nodes: Vec<Node>,
    /// Indexed by depth, so the first layer has no AND gates.
    pub(super) layers: Vec<Layer>,
    pub(super) row_bits: usize,
    pub(super) key_bits: usize,
    pub(super) outputs: Vec<Wire>,
}

impl Circuit {
    pub fn digest(&self) -> Digest {
        let mut nodes = Vec::with_capacity(self.nodes.len());
        for i in 0..self.nodes.len() {
            let node = self.nodes[i];
            nodes.push([node.kind, node.left, node.right, node.depth]);
        }
        hash::circuit(&nodes, &self.outputs)
    }
}

/// A circuit under construction. Asking for the same gate twice gives the same wire.
pub struct Builder {
    nodes: Vec<Node>,
    /// For each wire, the gates whose higher operand it is.
    users: Vec<Vec<Wire>>,
    row_bits: usize,
    key_bits: usize,
}

impl Builder {
    pub fn new(row_bits: usize, key_bits: usize) -> Self {
        let mut builder = Self {
            nodes: Vec::new(),
            users: Vec::new(),
            row_bits,
            key_bits,
        };
        builder.inputs(ROW, row_bits);
        builder.inputs(KEY, key_bits + 1);
        builder
    }

    fn inputs(&mut self, kind: u32, count: usize) {
        for i in 0..count {
            self.nodes.push(Node {
                kind,
                left: i as u32,
                right: 0,
                depth: 0,
            });
            self.users.push(Vec::new());
        }
    }

    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(XOR, a, b)
    }

    pub fn and(&mut self, a: Wire, b: Wire) -> Wire {
        self.gate(AND, a, b)
    }

    pub fn not(&mut self, a: Wire) -> Wire {
        let one = (self.row_bits + self.key_bits) as u32;
        self.gate(XOR, a, one)
    }

    /// Adds a wire to a sum, which is `None` while it is empty.
    pub fn add_to(&mut self, sum: Option<Wire>, term: Wire) -> Wire {
        match sum {
            Some(sum) => self.xor(sum, term),
            None => term,
        }
    }

    fn find(&self, kind: u32, left: Wire, right: Wire) -> Option<Wire> {
        let users = &self.users[right as usize];
        for i in 0..users.len() {
            let node = self.nodes[users[i] as usize];
            if node.kind == kind && node.left == left {
                return Some(users[i]);
            }
        }
        None
    }

    fn gate(&mut self, kind: u32, a: Wire, b: Wire) -> Wire {
        let (left, right) = if a < b { (a, b) } else { (b, a) };
        if let Some(wire) = self.find(kind, left, right) {
            return wire;
        }
        let (low, high) = (self.nodes[a as usize].depth, self.nodes[b as usize].depth);
        let deeper = if low < high { high } else { low };
        let wire = self.nodes.len() as u32;
        self.nodes.push(Node {
            kind,
            left,
            right,
            depth: deeper + (kind - XOR),
        });
        self.users.push(Vec::new());
        self.users[right as usize].push(wire);
        wire
    }

    /// Sorts the gates by depth.
    pub fn finish(self, outputs: Vec<Wire>) -> Circuit {
        let mut layers = Vec::new();
        for wire in 0..self.nodes.len() {
            let node = self.nodes[wire];
            let depth = node.depth as usize;
            if depth == layers.len() {
                layers.push(Layer {
                    ands: Vec::new(),
                    xors: Vec::new(),
                });
            }
            if node.kind == AND {
                layers[depth].ands.push(wire as u32);
            } else if node.kind == XOR {
                layers[depth].xors.push(wire as u32);
            }
        }
        Circuit {
            nodes: self.nodes,
            layers,
            row_bits: self.row_bits,
            key_bits: self.key_bits,
            outputs,
        }
    }
}

/// The wires from `start` on.
pub fn wires(start: usize, count: usize) -> Vec<Wire> {
    let mut wires = Vec::with_capacity(count);
    for i in 0..count {
        wires.push((start + i) as u32);
    }
    wires
}
