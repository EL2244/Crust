import StatisticalDifference.Constant.Approximation
import StatisticalDifference.Constant.Combination

/-!
# Building a V out of U's (Lemma 3.4)

Under heavy noise, `φ (λ x)` is nearly a parabola. Once the parabola is subtracted it is nearly a multiple of `x ^ 4`, and so on.
This gives every even power, and Weierstrass's theorem does the rest.
-/

noncomputable section
namespace StatisticalDifference
open Finset

/-- The paper's `𝓕`: the uniform limits on `[-1, 1]` of linear combinations of the functions `φ (λ x)` with
dyadic `λ ∈ [0, 1]`. -/
abbrev informationSpan : Submodule ℝ (ℝ → ℝ) := closedSpan (Set.Icc (-1) 1) fun (l : NoiseLevel) x => φ (l.val * x)

theorem NoiseLevel.abs_φ_le_one (l : NoiseLevel) (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : |φ (l.val * x)| ≤ 1 :=
  StatisticalDifference.abs_φ_le_one (abs_mul_le_one l.abs_val_le (abs_le.2 hx))

/-- Each term of the series can be isolated. -/
theorem term_mem_informationSpan (k : ℕ) : (fun x => φCoeff k * x ^ (2 * k)) ∈ informationSpan := by
  induction k using Nat.strong_induction_on with | _ k earlier
  refine mem_closedSpan_of_limit fun ε pos => ?_
  obtain ⟨l, l0, small⟩ : ∃ l : NoiseLevel, 0 < l.val ∧ l.val ^ 2 ≤ ε := by
    obtain ⟨t, small⟩ := exists_pow_lt_of_lt_one pos one_half_lt_one
    let l : NoiseLevel := ⟨1, t, Nat.one_le_two_pow⟩
    have eq : l.val = (1 / 2) ^ t := by simp [l, NoiseLevel.val]
    exact ⟨l, eq ▸ by positivity, (pow_le_of_le_one l.val_nonneg l.val_le_one two_ne_zero).trans (eq ▸ small.le)⟩
  -- Subtract the earlier terms from `φ (λ x)`, and divide by `λ ^ (2 k)`.
  have rest := informationSpan.sub_mem (self_mem_closedSpan l)
    (informationSpan.sum_smul_mem (fun i => l.val ^ (2 * i)) fun i hi => earlier i (mem_range.1 hi))
  refine ⟨_, informationSpan.smul_mem (l.val ^ (2 * k))⁻¹ rest, fun x hx => ?_⟩
  replace hx : |x| ≤ 1 := abs_le.2 hx
  have scale : 0 < l.val ^ (2 * k) := pow_pos l0 _
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  calc _ = |φ (l.val * x) - ∑ i ∈ range (k + 1), φCoeff i * (l.val * x) ^ (2 * i)| / |l.val ^ (2 * k)| := by
        simp only [← abs_div, sum_range_succ, mul_pow, mul_left_comm (φCoeff _)]
        rw [sub_add_eq_sub_sub, sub_div _ (_ * _), mul_div_cancel_left₀ _ scale.ne', inv_mul_eq_div]
    _ ≤ l.val ^ 2 := by
        rw [abs_of_pos scale, div_le_iff₀' scale, ← pow_add]
        refine (abs_φ_sub_sum_le (abs_mul_le_one l.abs_val_le hx) (k + 1)).trans ?_
        rw [mul_pow, pow_mul x]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sq_nonneg x) ((sq_le_one_iff_abs_le_one x).2 hx))
    _ ≤ ε := small

/-- Every even moment is available, because no coefficient of the series vanishes. -/
theorem even_pow_mem_informationSpan {k : ℕ} (h : k ≠ 0) : (fun x => x ^ (2 * k)) ∈ informationSpan :=
  (informationSpan.smul_mem_iff (φCoeff_pos h).ne').1 (term_mem_informationSpan k)

/-- **Lemma 3.4.** So is every even continuous function that vanishes at 0. -/
theorem mem_informationSpan_of_even {f : ℝ → ℝ} (cont : ContinuousOn f (Set.Icc (-1) 1)) (even : f.Even) (zero : f 0 = 0) :
    f ∈ informationSpan := mem_closedSpan_of_limit fun ε pos => by
  -- Weierstrass's theorem gives a polynomial in `x ^ 2`. Its constant term is small, and we drop it.
  obtain ⟨p, close⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun y => f √y)
    (cont.comp (by fun_prop) fun y hy => ⟨by linarith [y.sqrt_nonneg], Real.sqrt_le_one.2 hy.2⟩) _ (half_pos pos)
  replace close (x : ℝ) (hx : |x| ≤ 1) : |p.eval (x ^ 2) - f x| < ε / 2 := by
    have near := close (x ^ 2) ⟨sq_nonneg x, (sq_le_one_iff_abs_le_one x).2 hx⟩
    rwa [Real.sqrt_sq_eq_abs, abs_by_cases (f · = f x) rfl (even x)] at near
  refine ⟨fun x => p.eval (x ^ 2) - p.eval 0, ?_, fun x hx => ?_⟩
  · convert informationSpan.sum_smul_mem (t := range p.natDegree) (fun k => p.coeff (k + 1))
      fun k _ => even_pow_mem_informationSpan k.succ_ne_zero using 2 with x
    simp [p.eval_eq_sum_range, sum_range_succ', pow_mul]
  · have middle : |p.eval 0| < ε / 2 := by simpa [zero] using close 0 (by simp)
    rw [sub_right_comm]
    exact (abs_sub ..).trans (by linarith [close x (abs_le.2 hx)])

/-- The V. -/
theorem abs_mem_informationSpan : (fun x => |x|) ∈ informationSpan :=
  mem_informationSpan_of_even continuous_abs.continuousOn abs_neg abs_zero

end StatisticalDifference
