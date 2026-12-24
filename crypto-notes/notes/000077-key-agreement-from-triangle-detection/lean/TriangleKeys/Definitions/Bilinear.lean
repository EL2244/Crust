import Shared.LinearAlgebra.Definitions.Tensors

/-! # Bilinear algorithms for rectangular products (Section 7) -/

noncomputable section
namespace TriangleKeys
open Shared

/-- The paper's `ω(a, b, c)`: the infimum of the `w` such that a bilinear algorithm over the field with two elements
multiplies an `n ^ a × n ^ b` matrix by an `n ^ b × n ^ c` matrix with `O(n ^ w)` multiplications. -/
def bilinearExponent (a b c : ℝ) : ℝ :=
  sInf {w : ℝ | ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    (tensorRank (matMulTensor (ZMod 2) ⌈(n : ℝ) ^ a⌉₊ ⌈(n : ℝ) ^ b⌉₊ ⌈(n : ℝ) ^ c⌉₊) : ℝ) ≤ C * (n : ℝ) ^ w}

end TriangleKeys
