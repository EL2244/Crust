import CollisionMemory.Analysis.Exponential

/-! # Two estimates from the exponential series -/

noncomputable section
namespace AdviceCollisions
open Finset Filter CollisionMemory

theorem norm_expSlope_le {t x : ℂ} {r B : ℝ} (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ B) : ‖expSlope t x‖ ≤ B * Real.exp (r * B) := by
  have r_nonneg := (norm_nonneg t).trans ht
  have B_nonneg := (norm_nonneg x).trans hx
  unfold expSlope
  split_ifs with zero
  · exact hx.trans (le_mul_of_one_le_right B_nonneg (Real.one_le_exp (by positivity)))
  rw [norm_div, div_le_iff₀' (norm_pos_iff.2 zero)]
  calc _ ≤ ‖t‖ * (‖x‖ * Real.exp (‖t‖ * ‖x‖)) := by
        simpa [mul_assoc] using Complex.norm_exp_sub_sum_le_norm_mul_exp (t * x) 1
    _ ≤ _ := by gcongr

/-- If the moments of a complex measure grow like `r ^ k`, then its exponential moment is at most `exp r`. -/
theorem norm_sum_mul_exp_le {Q : Type} [Fintype Q] {t x : Q → ℂ} {C r : ℝ} (C_nonneg : 0 ≤ C) (r_nonneg : 0 ≤ r)
    (moments : ∀ k : ℕ, ‖∑ a, t a * x a ^ k‖ ≤ C * r ^ k) : ‖∑ a, t a * Complex.exp (x a)‖ ≤ C * Real.exp r := by
  refine le_of_tendsto' (tendsto_finsetSum univ fun a _ => (tendsto_exp_series (x a)).const_mul (t a)).norm fun n => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg r_nonneg n) C_nonneg)
  simp only [mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [← sum_div, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (moments k) (Nat.cast_nonneg _)

end AdviceCollisions
