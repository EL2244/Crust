import Mathlib

/-!
# Finner's inequality

Hölder's inequality asks that the exponents add up to at most one. For functions of independent variables, it is enough
that this holds among the functions that read any one variable. The proof integrates out one variable at a time.
-/

namespace FiveNGates

open Finset MeasureTheory Real Function Classical
open scoped ENNReal

variable {W J Ω : Type} [Fintype W] [Fintype J] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {p : J → ℝ} {reads : J → Set W}

/-- In Hölder's inequality, the exponents of constant functions do not count. -/
theorem holder_of_const {F : J → Ω → ℝ≥0∞} (measurable : ∀ j, Measurable (F j)) (nonneg : ∀ j, 0 ≤ p j) {S : Finset J}
    (few : ∑ j ∈ S, p j ≤ 1) (const : ∀ j ∉ S, ∀ ω ω', F j ω' = F j ω) :
    ∫⁻ ω, ∏ j, F j ω ^ p j ∂μ ≤ ∏ j, (∫⁻ ω, F j ω ∂μ) ^ p j := by
  have fixed (ω) : ∏ j ∈ Sᶜ, F j ω ^ p j = ∏ j ∈ Sᶜ, (∫⁻ ω, F j ω ∂μ) ^ p j :=
    prod_congr rfl fun j hj => by simp [const j (mem_compl.1 hj) ω]
  simp only [← prod_mul_prod_compl S, fixed]
  rw [lintegral_mul_const _ (by fun_prop)]
  gcongr ?_ * _
  simpa using ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ) S (g := fun _ => 1) aemeasurable_const
    (fun j _ => (measurable j).aemeasurable) _ (sub_add_cancel 1 _) (sub_nonneg.2 few) fun j _ => nonneg j

/-- **Finner's inequality.** -/
theorem finner {F : J → (W → Ω) → ℝ≥0∞} (measurable : ∀ j, Measurable (F j))
    (dependsOn : ∀ j, DependsOn (F j) (reads j)) (nonneg : ∀ j, 0 ≤ p j) (few : ∀ i, ∑ j with i ∈ reads j, p j ≤ 1) :
    ∫⁻ x, ∏ j, F j x ^ p j ∂.pi (fun _ => μ) ≤ ∏ j, (∫⁻ x, F j x ∂.pi fun _ => μ) ^ p j := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (.pi fun _ : W => μ)
  simp only [lintegral_eq_lmarginal_univ x]
  induction (univ : Finset W) using Finset.induction_on generalizing x with
  | empty => simp
  | insert i s new ih =>
    simp only [lmarginal_insert _ (measurable _) new]
    rw [lmarginal_insert _ (by fun_prop) new]
    refine (lintegral_mono fun _ => ih _).trans <| holder_of_const μ
      (fun j => ((measurable j).lmarginal _).comp (measurable_update x)) nonneg (few i) fun j unread y y' => ?_
    have same (y) : F j ∘ (update · i y) = F j := funext fun x => dependsOn j (by grind)
    simp only [comp_apply, lmarginal_update_of_notMem (measurable j) new, same]

/-- If each variable is read by at most `k` terms of a sum, then the exponential moments of the terms at `k` bound that
of the sum at `1`. -/
theorem lintegral_exp_sum_le {Y : J → (W → Ω) → ℝ} (measurable : ∀ j, Measurable (Y j))
    (dependsOn : ∀ j, DependsOn (Y j) (reads j)) {k : ℝ} (pos : 0 < k) (few : ∀ i, #{j | i ∈ reads j} ≤ k) {b : J → ℝ}
    (each : ∀ j, ∫⁻ x, .ofReal (exp (k * Y j x)) ∂.pi (fun _ => μ) ≤ .ofReal (exp (k * b j))) :
    ∫⁻ x, .ofReal (exp (∑ j, Y j x)) ∂.pi (fun _ => μ) ≤ .ofReal (exp (∑ j, b j)) := by
  have roots (y : J → ℝ) : ENNReal.ofReal (exp (∑ j, y j)) = ∏ j, ENNReal.ofReal (exp (k * y j)) ^ k⁻¹ := by
    simp only [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, mul_comm k, mul_inv_cancel_right₀ pos.ne']
    rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => exp_nonneg _]
  simp only [roots]
  refine (finner μ (by fun_prop) (fun j _ _ same => by rw [dependsOn j same]) (fun _ => by positivity)
    fun i => ?_).trans (prod_le_prod fun j _ => ENNReal.rpow_le_rpow (each j) (by positivity))
  simpa [mul_inv_le_iff₀ pos] using few i

end FiveNGates
