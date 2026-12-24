//! The matrices that serve all keys, expanded once in a process.

use std::sync::LazyLock;

use crate::keys::expand_shared;
use crate::ring::Matrix;

/// Aᵢ for i = `index` + 1 ≤ 6.
/// The loan is tied to the argument, since the translation to Lean reads no static loans.
pub fn shared(index: &usize) -> &Matrix {
    static SHARED: LazyLock<Vec<Matrix>> = LazyLock::new(expand_shared);
    &SHARED[*index]
}
