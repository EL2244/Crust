//! The function, the self-binding key, and the relation that ties them together (design, §3).

mod commitment;
mod constraints;
mod function;
mod state;
mod statement;
mod wires;

pub use commitment::KeyCommitment;
pub use constraints::{DEGREE, PRODUCT_CONSTRAINTS, RoundConstraints, product_constraint};
pub use function::Key;
pub use statement::{Statement, Value, WitnessBits};
