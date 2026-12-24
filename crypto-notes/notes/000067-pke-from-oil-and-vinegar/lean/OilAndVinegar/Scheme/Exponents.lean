import OilAndVinegar.Definitions.Construction

/-!
# The exponents of operators and mosaics

The constant `c₀` bounds how much the operators shrink, and says how much shrinking the noise can bear. So it may be
raised for operators and lowered for mosaics.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Filter

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] {ops : Operators F} {M : Mosaics F} {γ c₀ c₀' : ℝ}

/-- The grid is larger than a tile. -/
theorem Mosaics.Suitable.le_grid (hM : M.Suitable γ c₀) (γ_pos : 0 < γ) (γ_le : γ ≤ 1) : ∀ᶠ ℓ in atTop, ℓ ≤ M.grid ℓ := by
  filter_upwards [hM.large_grid, eventually_ge_atTop 1] with ℓ ⟨large, _⟩ one
  have : (ℓ : ℝ) ^ γ ≤ (M.grid ℓ : ℝ) ^ γ := calc
    _ ≤ (ℓ : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (by linarith)
    _ ≤ _ := by rw [Real.rpow_two]; linarith [sq_nonneg (ℓ : ℝ)]
  exact_mod_cast (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) γ_pos).1 this

theorem Operators.Suitable.raise (h : ops.Suitable γ c₀) (le : c₀ ≤ c₀') : ops.Suitable γ c₀' := by
  refine { h with shrink_little := ?_ }
  filter_upwards [h.shrink_little, eventually_ge_atTop 1] with s shrink one
  have : (s : ℝ) ^ (1 - c₀') ≤ (s : ℝ) ^ (1 - c₀) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (by linarith)
  linarith

theorem Mosaics.Suitable.lower (h : M.Suitable γ c₀) (γ_pos : 0 < γ) (γ_le : γ ≤ 1) (le : c₀' ≤ c₀) :
    M.Suitable γ c₀' := by
  refine { h with low_rank := ?_ }
  filter_upwards [h.low_rank, h.le_grid γ_pos γ_le, eventually_ge_atTop 1] with ℓ low large one E possible
  have side : 1 ≤ ℓ * M.grid ℓ := Nat.mul_pos one (one.trans large)
  exact (low E possible).trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast side) (by linarith))

end OilAndVinegar
