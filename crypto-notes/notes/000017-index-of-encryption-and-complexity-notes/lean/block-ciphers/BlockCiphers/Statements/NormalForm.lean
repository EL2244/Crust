import Mathlib
import Foundations.Circuit.ClassW
import Foundations.Program.Nodes

/-! # The normal form for layered functions

`F2` is the field of two elements. `InW f r B K` says that f is (r, B, K)-layered, and `HasProg g S` says that g has an
algebraic branching program of size S. These two are defined in the first two files imported above, in terms of
`Foundations.Model` and `Foundations.Bits.Affine`. All of them are in the library `common`. -/

namespace BlockCiphers.Statements
open Pke

/-- There are K linear maps with σ ≤ n / K^(1/e) output bits each, such that every layered function is a sum of 2^(K²)
products whose factor a reads k only through map a. At each input, at most one product is not zero. -/
def NormalForm : Prop :=
  ∀ r A : ℕ, ∃ e K₀ : ℕ, 0 < e ∧ ∀ K ≥ K₀, ∀ n : ℕ, K ≤ n → n ≤ K ^ A →
    ∃ σ : ℕ, σ ^ e * K ≤ n ^ e ∧ ∃ view : Fin K → (Fin n → F2) →ₗ[F2] (Fin σ → F2),
      ∀ p ≤ K ^ A, ∀ f : (Fin n → F2) × (Fin p → F2) → F2, InW f r (K ^ A) K →
        ∃ χ : (Fin (K ^ 2) → F2) → Fin K → (Fin σ → F2) × (Fin p → F2) → F2,
          (∀ μ a, HasProg (χ μ a) (2 ^ K ^ 3)) ∧
          (∀ k x, f (k, x) = ∑ μ, ∏ a, χ μ a (view a k, x)) ∧
          ∀ k x μ μ', (∀ a, χ μ a (view a k, x) = 1) → (∀ a, χ μ' a (view a k, x) = 1) → μ = μ'

end BlockCiphers.Statements
