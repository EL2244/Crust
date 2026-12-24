import Shared.LinearAlgebra.Logb

/-! # Real powers of a large integer -/

namespace FunctionInversion

/-- A positive power of `N` exceeds any constant once `N` is large. -/
theorem exists_forall_le_rpow (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ :=
  Filter.tendsto_atTop_atTop.1 ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop) C

theorem rpow_mul_le_of_le_rpow_one_sub {N T δ : ℝ} (pos : 0 < N) (h : T ≤ N ^ (1 - δ)) : N ^ δ * T ≤ N := by
  rwa [Real.rpow_sub pos, Real.rpow_one, le_div_iff₀' (Real.rpow_pos_of_pos pos δ)] at h

end FunctionInversion
