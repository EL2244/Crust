import StatisticalDifference.Definitions

/-! # The size of the exponent `R` (Section 5.1) -/

noncomputable section
namespace StatisticalDifference
open Filter

variable {α β δ : ℝ} {f g : ℕ → ℝ}

theorem R_nonneg (nonneg : 0 ≤ β) (gap : β < α) (le_one : α ≤ 1) : 0 ≤ R α β :=
  div_nonneg (mul_nonneg nonneg (sub_nonneg.2 le_one)) (mul_pos (nonneg.trans_lt gap) (sub_pos.2 gap)).le

/-- The condition of Sahai and Vadhan is that `R < 1`. -/
theorem R_lt_one_iff (nonneg : 0 ≤ β) (gap : β < α) : R α β < 1 ↔ β < α ^ 2 := by
  rw [R, div_lt_one (mul_pos (nonneg.trans_lt gap) (sub_pos.2 gap))]
  constructor <;> intro h <;> linarith

/-- `R` is at most the inverse of the gap. -/
theorem R_le_inv_gap (nonneg : 0 ≤ β) (gap : β < α) : R α β ≤ 1 / (α - β) := by
  have pos := nonneg.trans_lt gap
  rw [R, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one pos).2 (by linarith [mul_nonneg nonneg pos.le])) (sub_pos.2 gap).le

/-- It is of that order when the thresholds are bounded away from 0 and 1. -/
theorem le_R (pos : 0 < δ) (low : δ ≤ β) (gap : β < α) (high : α ≤ 1 - δ) : δ ^ 2 / (α - β) ≤ R α β := by
  rw [R, ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2 ?_) (sub_pos.2 gap).le
  exact (mul_le_of_le_one_right (sq_nonneg δ) (by linarith)).trans
    ((sq δ).trans_le (mul_le_mul low (by linarith) pos.le (by linarith)))

theorem Thresholds.cast_bounds (t : Thresholds) : (0 : ℝ) ≤ t.β ∧ (t.β : ℝ) < t.α ∧ (t.α : ℝ) ≤ 1 :=
  mod_cast ⟨t.nonneg, t.gap, t.le_one⟩

theorem Thresholds.R_nonneg (t : Thresholds) : 0 ≤ R t.α t.β :=
  let ⟨β0, gap, α1⟩ := t.cast_bounds
  StatisticalDifference.R_nonneg β0 gap α1

/-! ## For a nonnegative function, `O(log n)` means eventually at most `c log n` -/

theorem Logarithmic.of_le (h : Logarithmic g) (nonneg : ∀ n, 0 ≤ f n) (le : ∀ᶠ n in atTop, f n ≤ g n) : Logarithmic f :=
  (Asymptotics.IsBigO.of_norm_eventuallyLE (le.mono fun n => (Real.norm_of_nonneg (nonneg n)).trans_le)).trans h

theorem Logarithmic.exists_le (h : Logarithmic f) : ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, f n ≤ c * Real.logb 2 n := by
  obtain ⟨c, bound⟩ := h.bound
  refine ⟨c * Real.log 2, bound.mono fun n le => (Real.le_norm_self _).trans (le.trans_eq ?_)⟩
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.logb]
  field

theorem logarithmic_mul_logb (c : ℝ) : Logarithmic fun n => c * Real.logb 2 n :=
  (Real.isBigO_logb_log.comp_tendsto tendsto_top).const_mul_left c

end StatisticalDifference
