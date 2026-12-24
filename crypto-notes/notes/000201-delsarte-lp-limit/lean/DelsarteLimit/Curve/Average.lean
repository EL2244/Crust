import DelsarteLimit.Curve.Elliptic

/-! # Averages over the values of `Δ`

All of the sheet's dependence on elliptic integrals is through one positive measure on `(0, 1]`: the law of `d = Δ(θ)`
for a uniform acute angle `θ`, weighted by `k² cos² θ / Δ(θ)`. The functions `J`, `S` and `φ'` are integrals of rational
functions of `d` against it. We call these integrals averages, although the total mass is not `1`. This file also
defines the two real averages through which the curve meets the sheet. -/

noncomputable section

open Set Real MeasureTheory

namespace DelsarteLimit

/-- The weighted law of `Δ(θ)`. -/
def law (k : ℝ) : Measure ℝ := (angle.withDensity fun θ => .ofReal (k ^ 2 * (cos θ ^ 2 / Δ k θ))).map fun θ => Δ k θ

/-- The slope `φ'(q) = J / q` of the sheet at a real point `q`. As in `DualSheet`, this `φ` is the Legendre transform of
the paper's. -/
def realSlope (k q : ℝ) : ℝ := ∫ d, 1 / (√(4 * q ^ 2 + k ^ 2 * (1 - q ^ 2) ^ 2) + 2 * q * d) ∂law k

/-- The weight `J₁` at the top of the inner edge, in the form that it has in the proof of Lemma 13.2. -/
def topWeight (k : ℝ) : ℝ := (∫ d, (d + √(1 - k ^ 2))⁻¹ ∂law k) / 2

variable {k c ν : ℝ} {f g : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]

private theorem toReal_weight (k θ : ℝ) :
    (ENNReal.ofReal (k ^ 2 * (cos θ ^ 2 / Δ k θ))).toReal = k ^ 2 * (cos θ ^ 2 / Δ k θ) :=
  ENNReal.toReal_ofReal (by have := Δ_nonneg k θ; positivity)

theorem integral_law (k : ℝ) (hf : Measurable f) :
    ∫ d, f d ∂law k = k ^ 2 * ∫ θ, cos θ ^ 2 / Δ k θ * f (Δ k θ) ∂angle := by
  rw [law, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [toReal_weight, smul_eq_mul, mul_assoc, integral_const_mul]

theorem ae_law (hk : k ∈ Ioc 0 1) : ∀ᵐ d ∂law k, d ∈ Ioc 0 1 :=
  (ae_map_iff (by fun_prop) measurableSet_Ioc).2 <| (withDensity_absolutelyContinuous _ _).ae_le <|
    ae_acute.mono fun θ hθ => ⟨Δ_pos (Ioc_subset_Icc_self hk) hθ, Δ_le_one k θ⟩

theorem isFiniteMeasure_law (hk : k ∈ Ioc 0 1) : IsFiniteMeasure (law k) :=
  have := isFiniteMeasure_withDensity_ofReal ((integrable_density (Ioc_subset_Icc_self hk)).const_mul (k ^ 2)).2
  Measure.isFiniteMeasure_map _ _

/-- The total mass is `k b`, where `b = 1 - 2 β`. -/
theorem average_const (hk : k ∈ Ioc 0 1) (c : ℝ) : ∫ _, c ∂law k = c * (k * (1 - 2 * beta k)) := by
  rw [integral_law k measurable_const, integral_mul_const, beta_eq (Ioc_subset_Icc_self hk)]
  ring

/-- The first moment is elementary. -/
theorem average_id (hk : k ∈ Ioc 0 1) : ∫ d, d ∂law k = k ^ 2 / 2 := by
  rw [integral_law k measurable_id', mean_congr fun θ hθ => div_mul_cancel₀ _ (Δ_pos (Ioc_subset_Icc_self hk) hθ).ne',
    mean_cos_sq]
  ring

theorem neZero_law (hk : k ∈ Ioc 0 1) : NeZero (law k) :=
  ⟨fun zero => by simpa [zero, hk.1.ne'] using (average_id hk).symm⟩

theorem average_congr (hk : k ∈ Ioc 0 1) (h : ∀ d ∈ Ioc (0 : ℝ) 1, f d = g d) : ∫ d, f d ∂law k = ∫ d, g d ∂law k :=
  integral_congr_ae ((ae_law hk).mono h)

theorem average_pos (hk : k ∈ Ioc 0 1) (hf : Integrable f (law k)) (h : ∀ d ∈ Ioc (0 : ℝ) 1, 0 < f d) :
    0 < ∫ d, f d ∂law k :=
  have := neZero_law hk
  integral_pos_of_ae_pos hf ((ae_law hk).mono h)

theorem integrable_law (hk : k ∈ Ioc 0 1) {u : ℝ → E} (hu : ContinuousOn u (Icc 0 1)) : Integrable u (law k) :=
  have := isFiniteMeasure_law hk
  integrable_of_continuousOn isCompact_Icc ((ae_law hk).mono fun _ h => Ioc_subset_Icc_self h) hu

/-- The weight is at most `d`, so that `1 / d` can be averaged even for `k = 1`. -/
theorem integrable_inv_add (hk : k ∈ Ioc 0 1) (hν : 0 ≤ ν) : Integrable (fun d => (d + ν)⁻¹) (law k) := by
  rw [law, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [toReal_weight, smul_eq_mul, mul_assoc, Function.comp_apply] using
    (integrable_density_div (Ioc_subset_Icc_self hk) hν).const_mul (k ^ 2)

theorem average_inv_add_mem (hk : k ∈ Ioc 0 1) (hν : 0 ≤ ν) : ∫ d, (d + ν)⁻¹ ∂law k ∈ Ioc 0 1 := by
  refine ⟨average_pos hk (integrable_inv_add hk hν) fun d hd => inv_pos.2 (by linarith [hd.1]), ?_⟩
  have le := norm_integral_le_of_norm_le_const (ae_acute.mono fun _ => norm_density_div_le (Ioc_subset_Icc_self hk) hν)
  rw [probReal_univ, mul_one] at le
  rw [integral_law k (by fun_prop)]
  exact (mul_le_of_le_one_right (sq_nonneg k) ((le_norm_self _).trans le)).trans (pow_le_one₀ hk.1.le hk.2)

/-- The Cauchy–Schwarz inequality with the weights `d` and `1 / d`, combined with the fact that `1 / d` has average at
most `1`. -/
theorem norm_average_sq_le [NormedSpace ℝ E] (hk : k ∈ Ioc 0 1) {u : ℝ → E} (hf : Integrable f (law k)) (hc : 0 ≤ c)
    (le : ∀ d ∈ Ioc (0 : ℝ) 1, c * d * ‖u d‖ ^ 2 ≤ f d) : c * ‖∫ d, u d ∂law k‖ ^ 2 ≤ ∫ d, f d ∂law k := by
  have scale (v : E) : ‖√c • v‖ ^ 2 = c * ‖v‖ ^ 2 := by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt hc]
  rw [← scale, ← integral_smul]
  refine (norm_integral_sq_le (integrable_inv_add hk le_rfl) hf ((ae_law hk).mono fun d hd => ?_)).trans
    (mul_le_of_le_one_left (integral_nonneg_of_ae ((ae_law hk).mono fun d hd => ?_)) (average_inv_add_mem hk le_rfl).2)
  · rw [scale, add_zero, le_inv_mul_iff₀ hd.1]
    exact ⟨inv_pos.2 hd.1, by linarith [le d hd]⟩
  · exact (mul_nonneg (mul_nonneg hc hd.1.le) (sq_nonneg _)).trans (le d hd)

end DelsarteLimit
