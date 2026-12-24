import Mathlib
import Foundations.Math.Sizes
import Foundations.Extra

/-! # The cost of the listed entries

An inequality for the size Z₁ in Theorem 13.8: the factors that are polynomial in p are absorbed by a power of
2^(p+1). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

/-- Bounds the size of the circuit for one entry of an encoding (`UBlockChart.uTables`) times the bound on the lengths
and the dimension (`BlockChart.lens_le`), for a noise system with the parameters `p`, `d` and `σ`. -/
theorem cubic_size_mul_le {p σ : ℕ} (hσ : 0 < σ) (d : ℕ) :
    4 * (10 * p + 13) ^ 3 * (σ + 1) * ((20 * p + 44) * d) ≤ σ * d * 2 ^ (30 * (p + 1)) := by
  have two : 2 ≤ 2 ^ (p + 1) := Nat.le_self_pow p.succ_ne_zero 2
  have : p ≤ 2 ^ (p + 1) := p.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos p.le_succ)
  rw [pow_mul']
  generalize 2 ^ (p + 1) = Y at *
  have : 8 * (10 * p + 13) ^ 3 * (20 * p + 44) ≤ Y ^ 30 := by monomial_bound two
  calc _ ≤ 4 * (10 * p + 13) ^ 3 * (2 * σ) * ((20 * p + 44) * d) := by gcongr; omega
    _ = σ * d * (8 * (10 * p + 13) ^ 3 * (20 * p + 44)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

end Pke.IndependentFactors
