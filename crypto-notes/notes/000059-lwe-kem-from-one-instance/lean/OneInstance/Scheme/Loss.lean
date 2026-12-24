import OneInstance.Statements
import Shared.LinearAlgebra.Numerical

/-!
# The factor `ρ` and the loss, in numbers

The tactic `numerical` compares explicit real numbers by interval arithmetic, which the kernel carries out.
-/

namespace OneInstance
open Finset

namespace Parameters
variable (P : Parameters)

theorem one_le_ρ : 1 ≤ P.ρ := one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

theorem ρ_nonneg : 0 ≤ P.ρ := zero_le_one.trans P.one_le_ρ

theorem ρ_le_exp : P.ρ ≤ Real.exp ((P.n + P.n).choose 2 / 2 ^ 30) := by
  rw [Nat.choose_two_right, ← sum_range_id, Nat.cast_sum, sum_div]
  exact Real.prod_one_add_le_exp_sum _ fun _ => by positivity

end Parameters

theorem ρ₁_le : set₁.ρ ≤ 1.0178 := set₁.ρ_le_exp.trans (by numerical)
theorem ρ₂_le : set₂.ρ ≤ 1.0318 := set₂.ρ_le_exp.trans (by numerical)
theorem ρ₃_le : set₃.ρ ≤ 1.05006 := set₃.ρ_le_exp.trans (by numerical)

theorem ρ₁_pow_le : set₁.ρ ^ set₁.ℓ ≤ 2 ^ (0.82 : ℝ) := (pow_le_pow_left₀ set₁.ρ_nonneg ρ₁_le _).trans (by numerical)
theorem ρ₂_pow_le : set₂.ρ ^ set₂.ℓ ≤ 2 ^ (1.63 : ℝ) := (pow_le_pow_left₀ set₂.ρ_nonneg ρ₂_le _).trans (by numerical)
theorem ρ₃_pow_le : set₃.ρ ^ set₃.ℓ ≤ 2 ^ (2.89 : ℝ) := (pow_le_pow_left₀ set₃.ρ_nonneg ρ₃_le _).trans (by numerical)

/-- **The loss** for one ciphertext. -/
theorem loss : Loss := by
  have bound {P : Parameters} {ρ total : ℝ} (ties : P.ρ ≤ ρ) (nonneg : 0 ≤ P.Λ)
      (product : ρ ^ P.ℓ * P.ℓ ^ 2 * P.Λ ≤ total) : P.ρ ^ P.ℓ * P.ℓ ^ 2 * P.Λ ≤ total := by
    have := P.ρ_nonneg
    exact le_trans (by gcongr) product
  refine ⟨bound ρ₁_le ?_ ?_, bound ρ₂_le ?_ ?_, bound ρ₃_le ?_ ?_⟩ <;> numerical

end OneInstance
