import Mathlib

/-! # Tensor rank and the exponent of matrix multiplication

A tensor is the array of its coefficients. -/

noncomputable section

namespace Shared

variable {F : Type*} [CommSemiring F]

/-- The rank of a tensor of order three: the least number of products `a ⊗ b ⊗ c` that sum to it. -/
def tensorRank {ι κ μ : Type*} [Finite ι] [Finite κ] [Finite μ] (T : ι → κ → μ → F) : ℕ :=
  sInf {r | ∃ (a : Fin r → ι → F) (b : Fin r → κ → F) (c : Fin r → μ → F),
    ∀ i j k, T i j k = ∑ s, a s i * b s j * c s k}

/-- The rank of a tensor of order `d`: the least number of products `c · v₁ ⊗ ⋯ ⊗ v_d` that sum to it. -/
def tensorRankOfOrder {d : ℕ} {ι : Fin d → Type*} [∀ j, Finite (ι j)] (T : (∀ j, ι j) → F) : ℕ :=
  sInf {r | ∃ (c : Fin r → F) (v : Fin r → ∀ j, ι j → F), ∀ x, T x = ∑ s, c s * ∏ j, v s j (x j)}

variable (F)

/-- The tensor `∑ x_ij y_jk z_ki` of the product of an `l × m` matrix and an `m × n` matrix. -/
def matMulTensor (l m n : ℕ) (x : Fin l × Fin m) (y : Fin m × Fin n) (z : Fin n × Fin l) : F :=
  if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

/-- The exponent `ω` of matrix multiplication over `F`: the infimum of the `τ` such that the product of two `n × n`
matrices has rank `O(n ^ τ)`. It is meant for fields. -/
def matMulExponent : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, ∀ n : ℕ, 0 < n → (tensorRank (matMulTensor F n n n) : ℝ) ≤ C * (n : ℝ) ^ τ}

end Shared
