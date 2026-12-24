import AdaptiveCoinFlipping.Statements
import AdaptiveCoinFlipping.Examples.Polls
import AdaptiveCoinFlipping.Examples.Margin
import Shared.LinearAlgebra.Numerical

/-!
# Majority

The best attack adds `k` votes to `n - k` fair ones. For `k = c √n` the central limit theorem gives its chance of
success, and the rest is a matter of estimating the normal tail.
-/

namespace AdaptiveCoinFlipping

open Filter Real Topology Protocol

theorem majority_best_attack : MajorityBestAttack := by
  intro n k b p hk
  have favors : Favors b b fun heads => n < 2 * heads := fun x a => by cases a <;> cases b <;> simp <;> omega
  refine (canForce_poll_iff (mem_support_coin_half b) favors hk).trans ?_
  cases b <;> simp [stuffed]

theorem Φ_eq_normalCDF (c : ℝ) : Φ c = normalCDF c := ProbabilityTheory.cdf_eq_real _ c

theorem majority_limit : MajorityLimit := by
  intro c p b hc
  rw [Φ_eq_normalCDF]
  -- The attack wins unless the fair votes go the other way by a margin of `k`.
  let success (n k : ℕ) : ℝ := if b then 1 - marginCDF (n - k) (-k) else marginCDF (n - k) k
  obtain ⟨many, deviations⟩ := tendsto_remaining_votes hc
  have best : ∀ᶠ n in atTop, (majority n).CanForce (c * √n) b p ↔ p ≤ success n ⌊c * √n⌋₊ := by
    filter_upwards [many.eventually_gt_atTop 0] with n pos
    rw [← canForce_floor (by positivity)]
    generalize ⌊c * √n⌋₊ = k at pos ⊢
    rw [majority_best_attack n k b p (by omega)]
    refine iff_of_eq (congrArg (p ≤ ·) ?_)
    cases b <;> simp only [success, marginCDF, ← Law.pr_not, ite_true, ite_false, Bool.false_eq_true] <;>
      exact Law.pr_congr _ fun heads => by simp only [sub_le_iff_le_add, le_neg_add_iff_add_le]; norm_cast; omega
  have limit : Tendsto (fun n : ℕ => success n ⌊c * √n⌋₊) atTop (𝓝 (normalCDF c)) := by
    cases b
    · exact tendsto_marginCDF many deviations
    · simpa [success, normalCDF_neg] using
        (tendsto_marginCDF many (deviations.neg.congr fun n => (neg_div _ _).symm)).const_sub 1
  constructor <;> intro hp
  · filter_upwards [best, limit.eventually_const_lt hp] with n best near using best.2 near.le
  · filter_upwards [best, limit.eventually_lt_const hp] with n best near using mt best.1 (not_le.2 near)

theorem majority_withstands : MajorityWithstands := by
  intro C hC
  obtain ⟨p, above, lt_one⟩ := exists_between ((Φ_eq_normalCDF C).trans_lt (normalCDF_lt_one C))
  exact withstands_iff.2 ⟨p, lt_one, eventually_all.2 fun b => (majority_limit C p b hC).2 above⟩

theorem majority_ninety_nine_percent : MajorityNinetyNinePercent := by
  intro b
  refine ((majority_limit 2.3 0.99 b (by norm_num)).2 ?_).and ((majority_limit 2.4 0.99 b (by norm_num)).1 ?_)
  · have : 0.01 < 2.3 / (1 + 2.3 ^ 2) * normalPDF 2.3 := by rw [normalPDF_def]; numerical
    linarith [le_one_sub_normalCDF 2.3, Φ_eq_normalCDF 2.3]
  · have : normalPDF 2.4 < 0.024 := by rw [normalPDF_def]; numerical
    linarith [mul_one_sub_normalCDF_le 2.4, Φ_eq_normalCDF 2.4]

/-- The normal tail, which is about `exp (-t² / 2)`, soon exceeds `2 exp (-t²)`. -/
theorem lt_one_sub_normalCDF {t : ℝ} (ht : 2.6 ≤ t) : 2 * exp (-t ^ 2) < 1 - normalCDF t := by
  have pos : 0 < t := by linarith
  have sq_large : 2.6 ^ 2 ≤ t ^ 2 := by gcongr
  have root : √(2 * π) ≤ 3 := by numerical
  have tangent : 20 * (t ^ 2 / 2 - 3 + 1) ≤ exp (t ^ 2 / 2) :=
    (mul_le_mul (show 20 ≤ exp 3 by numerical) (add_one_le_exp _) (by linarith) (exp_pos _).le).trans_eq
      (by rw [← exp_add, add_sub_cancel])
  have growth : 6 * (1 + t ^ 2) < t * exp (t ^ 2 / 2) := by
    linarith [mul_le_mul_of_nonneg_right ht (exp_pos (t ^ 2 / 2)).le]
  calc 2 * exp (-t ^ 2) = 6 * (1 + t ^ 2) * (exp (-t ^ 2) / (3 * (1 + t ^ 2))) := by field_simp; ring
    _ < t * exp (t ^ 2 / 2) * (exp (-t ^ 2) / (3 * (1 + t ^ 2))) := mul_lt_mul_of_pos_right growth (by positivity)
    _ = t / (1 + t ^ 2) * (exp (-t ^ 2 / 2) / 3) := by
      rw [show -t ^ 2 / 2 = t ^ 2 / 2 + -t ^ 2 by ring, exp_add]
      field_simp
    _ ≤ t / (1 + t ^ 2) * normalPDF t := by rw [normalPDF_def]; gcongr
    _ ≤ 1 - normalCDF t := le_one_sub_normalCDF t

theorem dependence_on_epsilon : DependenceOnEpsilon := by
  intro ε hε small
  have large : 2.6 ≤ √(log (1 / ε)) :=
    calc 2.6 ≤ √(log (1 / (1 / 1000))) := by numerical
      _ ≤ _ := sqrt_le_sqrt (log_le_log (by norm_num) (one_div_le_one_div_of_le hε small))
  have tail := lt_one_sub_normalCDF large
  have back : exp (-√(log (1 / ε)) ^ 2) = ε := by
    rw [sq_sqrt (log_nonneg (one_le_one_div hε (by linarith))), one_div, log_inv, neg_neg, exp_log hε]
  have safe (b) := (majority_limit (√(log (1 / ε))) (1 - 2 * ε) b (sqrt_nonneg _)).2 (by rw [Φ_eq_normalCDF]; linarith)
  filter_upwards [eventually_all.2 safe] with n safe
  rwa [not_exists, sqrt_mul n.cast_nonneg, mul_comm]

end AdaptiveCoinFlipping
