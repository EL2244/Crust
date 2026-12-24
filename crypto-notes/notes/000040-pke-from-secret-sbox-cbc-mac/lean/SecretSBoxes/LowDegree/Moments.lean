import SecretSBoxes.LowDegree.Correlations
import SecretSBoxes.LowDegree.MatrixSums
import SecretSBoxes.LowDegree.Walk

/-!
# Lemma 10.2: for two random S-boxes, the walk mixes fast

`N Δ` is a sum of `N` matrices, one for each entry of `S`. We make them independent by trading `S` for a uniform
function. The norm of the sum then has mean `O(√(N w))`, and it exceeds that by `t` with probability `exp (-Ω(t))`.
A tail this thin, for a sum of `N` terms, comes from the small variance in each direction, and so from the other
S-box `T`.
-/

namespace SecretSBoxes.LowDegree
open Real Matrix Finset

variable {w : ℕ}

theorem sum_summand_eq (S T : SBox w) : ∑ v, summand T v (S v) = (N w : ℝ) • deviation S T := by
  have N_pos : (0 : ℝ) < N w := by positivity
  ext d d'
  simp only [Matrix.sum_apply, Matrix.smul_apply, summand, deviation, of_apply, Law.pr_eq, ex_unif (Word w),
    sum_sub_distrib, sum_const, card_univ, card_word, nsmul_eq_mul, smul_eq_mul, mul_sub, mul_div_cancel₀ _ N_pos.ne']

/-- For a fixed `T` and a uniform function in place of `S`: the mean, the variance and the tail. -/
theorem ex_exp_independent_le (large : 2 ≤ w) (T : SBox w) :
    ((unif (Table w)).ex fun F => exp (∑ v, summand T v (F v)).opNorm) ≤
      exp (18 * √(N w * w) + 2 * (linearity T ^ 2 / N w)) := by
  have mean := ex_opNorm_le (opNorm_summand_le T) (sum_summand T) (k := w) (by omega) (card_word w).le
  rw [card_word] at mean
  exact (ex_exp_opNorm_le (opNorm_summand_le T) (sum_summand T) (variance_summand_le T)).trans
    (exp_le_exp.2 (by linarith))

/-- For a fixed `T` and a uniform permutation `S`. -/
theorem ex_exp_deviation_le_of_fixed (large : 2 ≤ w) (T : SBox w) :
    ((unif (SBox w)).ex fun S => exp (N w / 32 * (deviation S T).opNorm)) ≤
      exp (2 * √(N w * w)) * exp (linearity T ^ 2 / (8 * N w)) := by
  have convex : ConvexOn ℝ Set.univ fun A : Matrix (Word w) (Word w) ℝ => A.opNorm * (1 / 16) :=
    ⟨convex_univ, fun A _ B _ a b a_nonneg b_nonneg _ => by
      have triangle := opNorm_add_le (a • A) (b • B)
      simp only [opNorm_real_smul, abs_of_nonneg a_nonneg, abs_of_nonneg b_nonneg, smul_eq_mul] at triangle ⊢
      linarith⟩
  calc ((unif (SBox w)).ex fun S => exp (N w / 32 * (deviation S T).opNorm))
      = (unif (SBox w)).ex fun S => exp (((1 / 2 : ℝ) • ∑ v, summand T v (S v)).opNorm * (1 / 16)) :=
        Law.ex_congr _ fun S => congrArg exp (by
          rw [sum_summand_eq, smul_smul, opNorm_real_smul, abs_of_nonneg (by positivity)]
          ring)
    _ ≤ (unif (Table w)).ex fun F => exp ((∑ v, summand T v (F v)).opNorm * (1 / 16)) :=
        ex_perm_le_ex_function (four_le_card_word large) (summand T) (sum_summand T)
          (convexOn_exp.comp_of_mapsTo convex (fun _ _ _ _ => exp_le_exp.2) fun _ _ => trivial)
    _ ≤ exp ((18 * √(N w * w) + 2 * (linearity T ^ 2 / N w)) * (1 / 16)) :=
        ex_exp_mul_le (ex_exp_independent_le large T) (by norm_num) (by norm_num)
    _ ≤ _ := by
        rw [← exp_add, exp_le_exp, mul_comm 8, ← div_div]
        linarith [sqrt_nonneg (N w * w)]

/-- For independent uniform S-boxes, `N ‖Δ‖` is `O(√(N w))` with an exponential tail. -/
theorem ex_exp_deviation_le (large : 2 ≤ w) :
    ((unif (SBox w)).ex fun S => (unif (SBox w)).ex fun T => exp (N w / 32 * (deviation S T).opNorm)) ≤
      exp (6 * √(N w * w)) := by
  have w_le : (w : ℝ) ≤ √(N w * w) := le_sqrt_of_sq_le (by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right w Nat.lt_two_pow_self.le)
  rw [Law.ex_comm]
  calc _ ≤ (unif (SBox w)).ex fun T => exp (2 * √(N w * w)) * exp (linearity T ^ 2 / (8 * N w)) :=
        Law.ex_mono _ (ex_exp_deviation_le_of_fixed large)
    _ ≤ exp (2 * √(N w * w)) * exp (4 * w) := by
        rw [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left (ex_exp_linearity_le large) (exp_pos _).le
    _ ≤ exp (6 * √(N w * w)) := by
        rw [← exp_add, exp_le_exp]
        linarith

/-- **Lemma 10.2.** -/
theorem deviation_moments : ∃ c > (0 : ℝ), ∀ w ≥ 2, ∀ p : ℕ, 1 ≤ p →
    ((unif (SBox w)).ex fun S => (unif (SBox w)).ex fun T => (deviation S T).opNorm ^ p) ≤
      (c * (√(w / N w) + p / N w)) ^ p := by
  refine ⟨192, by norm_num, fun w large p p_pos => ?_⟩
  have N_pos : (0 : ℝ) < N w := by positivity
  have moment := ex_pow_le_of_ex_exp_le (μ := (unif (SBox w)).prod (unif (SBox w)))
    (Y := fun keys => N w / 32 * (deviation keys.1 keys.2).opNorm) (ex_exp_deviation_le large)
    (fun _ => mul_nonneg (by positivity) (opNorm_nonneg _)) (by positivity) p_pos
  simp only [mul_pow, Law.ex_const_mul, Law.ex_prod] at moment
  have root : √(N w * w) = N w * √(w / N w) := by
    rw [show (N w * w : ℝ) = N w ^ 2 * (w / N w) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq N_pos.le]
  refine le_of_mul_le_mul_left (moment.trans ?_) (by positivity)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  calc 6 * √(N w * w) + p ≤ 6 * (N w * √(w / N w)) + 6 * p := by linarith [p.cast_nonneg (α := ℝ)]
    _ = N w / 32 * (192 * (√(w / N w) + p / N w)) := by field_simp; ring

end SecretSBoxes.LowDegree
