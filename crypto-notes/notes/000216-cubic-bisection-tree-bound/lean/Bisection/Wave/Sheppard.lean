import Shared.Probability.Gaussian.Linear

/-! # Sheppard's formula

Two centered jointly Gaussian variables with correlation `ρ` have different signs with probability `arccos ρ / π`. The
probability depends only on the covariances, so we may think of two directions in the plane. As a function of the angle
between them it is additive, and therefore linear. -/

noncomputable section

open MeasureTheory Real Matrix

namespace Bisection

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a b c : ι → ℝ}

/-- A Gaussian of positive variance is almost never zero. -/
theorem ae_dotProduct_ne_zero (pos : 0 < a ⬝ᵥ a) : ∀ᵐ x ∂stdGaussian ι, a ⬝ᵥ x ≠ 0 := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (toNNReal_pos.2 pos).ne'
  refine ae_of_ae_map (f := (a ⬝ᵥ ·)) (p := (· ≠ 0)) (by fun_prop) ?_
  rw [stdGaussian_map_dotProduct]
  exact Measure.ae_ne _ 0

/-- The linear forms `a` and `b` have different signs. -/
def signsDiffer (a b : ι → ℝ) : Set (ι → ℝ) := {x | ¬(0 ≤ a ⬝ᵥ x ↔ 0 ≤ b ⬝ᵥ x)}

theorem measurableSet_signsDiffer (a b : ι → ℝ) : MeasurableSet (signsDiffer a b) :=
  (Measurable.iff (by fun_prop) (by fun_prop)).not.setOf

/-- The probability that the linear forms `a` and `b` have different signs at a standard Gaussian point. -/
def disagreement (a b : ι → ℝ) : ℝ := (stdGaussian ι).real (signsDiffer a b)

/-- The probability of different signs depends only on the covariances. -/
theorem disagreement_congr {a' b' : κ → ℝ} (aa : a ⬝ᵥ a = a' ⬝ᵥ a') (ab : a ⬝ᵥ b = a' ⬝ᵥ b') (bb : b ⬝ᵥ b = b' ⬝ᵥ b') :
    disagreement a b = disagreement a' b' := by
  have covariances : of (cond · a b) * (of (cond · a b))ᵀ = of (cond · a' b') * (of (cond · a' b'))ᵀ := by
    ext k l
    cases k <;> cases l
    exacts [bb, (dotProduct_comm b a).trans (ab.trans (dotProduct_comm a' b')), ab, aa]
  have event : MeasurableSet {y : Bool → ℝ | ¬(0 ≤ y true ↔ 0 ≤ y false)} :=
    (Measurable.iff (by fun_prop) (by fun_prop)).not.setOf
  have law := congrFun (congrArg Measure.real (stdGaussian_map_mulVec_congr covariances))
    {y | ¬(0 ≤ y true ↔ 0 ≤ y false)}
  rw [map_measureReal_apply (by fun_prop) event, map_measureReal_apply (by fun_prop) event] at law
  exact law

/-- If `b` lies in the angle between `a` and `c`, then the sign almost never changes twice on the way from `a` through
`b` to `c`. -/
theorem disagreement_add {s t u : ℝ} (pos : 0 < a ⬝ᵥ a) (hs : 0 < s) (ht : 0 < t) (hu : 0 ≤ u)
    (between : ∀ x, u * b ⬝ᵥ x = s * a ⬝ᵥ x + t * c ⬝ᵥ x) : disagreement a c = disagreement a b + disagreement b c := by
  have once : ∀ᵐ x ∂stdGaussian ι, (0 ≤ a ⬝ᵥ x ↔ 0 ≤ c ⬝ᵥ x) → (0 ≤ a ⬝ᵥ x ↔ 0 ≤ b ⬝ᵥ x) := by
    refine (ae_dotProduct_ne_zero pos).mono fun x ne same => ⟨fun ha => ?_, fun hb => ?_⟩ <;> by_contra neg
    · linarith [between x, mul_pos hs (lt_of_le_of_ne ha ne.symm), mul_nonneg ht.le (same.1 ha),
        mul_nonpos_of_nonneg_of_nonpos hu (not_le.1 neg).le]
    · linarith [between x, mul_neg_of_pos_of_neg hs (not_le.1 neg), mul_nonneg hu hb,
        mul_neg_of_pos_of_neg ht (not_le.1 (mt same.2 neg))]
  rw [disagreement, ← measureReal_inter_add_sdiff (measurableSet_signsDiffer a b)]
  refine congrArg₂ (· + ·) ?_ ?_
  all_goals
    refine measureReal_congr (Filter.Eventually.set_eq (once.mono fun x h => ?_))
    simp only [signsDiffer, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto

/-- Opposite forms almost surely have different signs. -/
theorem disagreement_neg (pos : 0 < a ⬝ᵥ a) : disagreement a (-a) = 1 := by
  rw [← probReal_univ (μ := stdGaussian ι)]
  refine measureReal_congr (Filter.Eventually.set_eq ((ae_dotProduct_ne_zero pos).mono fun x ne => ?_))
  simp only [signsDiffer, neg_dotProduct, Set.mem_ofPred_eq, Set.mem_univ]
  grind

/-- An additive function on `[0, 1]` that is never negative is linear, since doubling the argument doubles the error. -/
theorem eq_self_of_additive {g : ℝ → ℝ} (nonneg : ∀ t, 0 ≤ g t) (one : g 1 = 1)
    (add : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → g (s + t) = g s + g t) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : g t = t := by
  have rest (t) (h0 : 0 ≤ t) (h1 : t ≤ 1) : g t + g (1 - t) = 1 := by
    rw [← add t (1 - t) h0 (sub_nonneg.2 h1) (by linarith), add_sub_cancel, one]
  have close (n : ℕ) : |g t - t| ≤ (1 / 2) ^ n := by
    induction n generalizing t with
    | zero => rw [pow_zero, abs_le]; constructor <;> linarith [rest t h0 h1, nonneg t, nonneg (1 - t)]
    | succ n ih =>
      have half (s) (h0 : 0 ≤ s) (h1 : s + s ≤ 1) : |g s - s| ≤ (1 / 2) ^ (n + 1) := by
        have doubled := abs_le.1 (ih (add_nonneg h0 h0) h1)
        rw [pow_succ, abs_le]
        constructor <;> linarith [add s s h0 h0 h1, doubled.1, doubled.2]
      obtain small | large := le_total (t + t) 1
      · exact half t h0 small
      · rw [show g t - t = -(g (1 - t) - (1 - t)) by linarith [rest t h0 h1], abs_neg]
        exact half (1 - t) (sub_nonneg.2 h1) (by linarith)
  by_contra ne
  obtain ⟨n, far⟩ := exists_pow_lt_of_lt_one (abs_pos.2 (sub_ne_zero.2 ne)) (by norm_num : (1 / 2 : ℝ) < 1)
  exact not_le.2 far (close n)

/-- The vector in the plane with length `r` and angle `π t`. -/
def polar (r t : ℝ) : Fin 2 → ℝ := ![r * cos (π * t), r * sin (π * t)]

theorem polar_dotProduct (r s t : ℝ) : polar r s ⬝ᵥ polar r t = r ^ 2 * cos (π * (t - s)) := by
  rw [polar, polar, vec2_dotProduct', mul_sub, cos_sub]
  ring

/-- Two forms on the plane at the angle `π t` have different signs with probability `t`. -/
theorem disagreement_polar {r t : ℝ} (hr : 0 < r) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    disagreement (polar r 0) (polar r t) = t := by
  have pos : 0 < polar r 0 ⬝ᵥ polar r 0 := by rw [polar_dotProduct]; simpa using pow_pos hr 2
  have zero : disagreement (polar r 0) (polar r 0) = 0 := by simp [disagreement, signsDiffer]
  refine eq_self_of_additive (g := fun t => disagreement (polar r 0) (polar r t)) (fun _ => measureReal_nonneg) ?_
    (fun s t hs ht total => ?_) h0 h1
  · rw [show polar r 1 = -polar r 0 by ext i; fin_cases i <;> simp [polar], disagreement_neg pos]
  obtain rfl | hs := hs.eq_or_lt
  · rw [zero_add, zero, zero_add]
  obtain rfl | ht := ht.eq_or_lt
  · rw [add_zero, zero, add_zero]
  have rotate : disagreement (polar r 0) (polar r t) = disagreement (polar r s) (polar r (s + t)) := by
    apply disagreement_congr <;> simp only [polar_dotProduct, sub_self, sub_zero, add_sub_cancel_left]
  have sin_pos {t} (h0 : 0 < t) (h1 : t < 1) : 0 < sin (π * t) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (mul_lt_of_lt_one_right pi_pos h1)
  rw [rotate]
  refine disagreement_add pos (sin_pos ht (by linarith)) (sin_pos hs (by linarith))
    (sin_nonneg_of_nonneg_of_le_pi (mul_pos pi_pos (add_pos hs ht)).le (mul_le_of_le_one_right pi_pos.le total))
    fun x => ?_
  simp only [polar, vec2_dotProduct, cons_val_zero, cons_val_one, mul_zero, cos_zero, sin_zero, mul_add π, sin_add,
    cos_add]
  linear_combination r * x 0 * sin (π * t) * sin_sq_add_cos_sq (π * s)

/-- **Sheppard's formula**, for two Gaussians of the same variance `v`. -/
theorem sheppard {v : ℝ} (pos : 0 < v) (aa : a ⬝ᵥ a = v) (bb : b ⬝ᵥ b = v) :
    disagreement a b = arccos (a ⬝ᵥ b / v) / π := by
  have square (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  have lower := square (a + b)
  have upper := square (a - b)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm b a] at lower upper
  rw [← disagreement_polar (sqrt_pos.2 pos) (div_nonneg (arccos_nonneg (a ⬝ᵥ b / v)) pi_pos.le)
    ((div_le_one pi_pos).2 (arccos_le_pi _))]
  apply disagreement_congr <;> rw [polar_dotProduct, sq_sqrt pos.le]
  · simp [aa]
  · rw [sub_zero, mul_div_cancel₀ _ pi_pos.ne',
      cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 (by linarith)), mul_div_cancel₀ _ pos.ne']
  · simp [bb]

end Bisection
