import Mathlib

/-! # Three facts about integrals

Strict monotonicity, the Cauchy–Schwarz inequality without square roots, and differentiation under an integral over a
compact set. -/

open Set Filter Topology MeasureTheory

namespace DelsarteLimit

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {f g : X → ℝ}

theorem integral_lt_integral_of_ae_lt [NeZero μ] (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x < g x) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have le : f ≤ᵐ[μ] g := h.mono fun _ => le_of_lt
  refine (integral_mono_ae hf hg le).lt_of_ne fun same => ?_
  obtain ⟨x, lt, eq⟩ := (h.and ((integral_eq_iff_of_ae_le hf hg le).1 same)).exists
  exact lt.ne eq

theorem integral_pos_of_ae_pos [NeZero μ] (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  simpa using integral_lt_integral_of_ae_lt (integrable_zero X ℝ μ) hf h

/-- The Cauchy–Schwarz inequality. -/
theorem norm_integral_sq_le [NormedSpace ℝ E] {u : X → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, 0 < f x ∧ ‖u x‖ ^ 2 ≤ f x * g x) : ‖∫ x, u x ∂μ‖ ^ 2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have quadratic (t : ℝ) : 0 ≤ (∫ x, f x ∂μ) * (t * t) + 2 * ‖∫ x, u x ∂μ‖ * t + ∫ x, g x ∂μ := by
    have : ‖∫ x, (2 * t) • u x ∂μ‖ ≤ ∫ x, |t| ^ 2 * f x + g x ∂μ :=
      norm_integral_le_of_norm_le ((hf.const_mul _).add hg) <| h.mono fun x ⟨pos, le⟩ => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
        exact le_of_mul_le_mul_left (by linarith [sq_nonneg (|t| * f x - ‖u x‖)]) pos
    rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_two, integral_add (hf.const_mul _) hg,
      integral_const_mul, sq_abs] at this
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs t) (norm_nonneg (∫ x, u x ∂μ))]
  have := discrim_le_zero quadratic
  rw [discrim] at this
  linarith

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] {K : Set X}

theorem integrable_of_continuousOn {u : X → E} (hK : IsCompact K) (supp : ∀ᵐ x ∂μ, x ∈ K) (hu : ContinuousOn u K) :
    Integrable u μ :=
  Measure.restrict_eq_self_of_ae_mem supp ▸ hu.integrableOn_compact hK

/-- We may differentiate under an integral over a compact set, if the derivative is jointly continuous. -/
theorem hasDerivAt_integral_of_continuous {𝕜 : Type*} [RCLike 𝕜] {F F' : 𝕜 → X → 𝕜} {U : Set 𝕜} {a : 𝕜}
    (hK : IsCompact K) (hU : U ∈ 𝓝 a) (int : ∀ y ∈ U, Integrable (F y) μ)
    (hd : ∀ᵐ x ∂μ, x ∈ K ∧ ∀ y ∈ U, HasDerivAt (F · x) (F' y x) y)
    (cont : ∀ y ∈ U, ∀ x ∈ K, ContinuousAt (fun p : 𝕜 × X => F' p.1 p.2) (y, x)) :
    HasDerivAt (fun y => ∫ x, F y x ∂μ) (∫ x, F' a x ∂μ) a := by
  obtain ⟨V, hV, sub, compact⟩ := local_compact_nhds hU
  obtain ⟨C, hC⟩ := (compact.prod hK).exists_bound_of_continuousOn
    fun p hp => (cont p.1 (sub hp.1) p.2 hp.2).continuousWithinAt
  have ha := mem_of_mem_nhds hU
  have int' : Integrable (F' a) μ := integrable_of_continuousOn hK (hd.mono fun _ => And.left)
    fun x hx => ((cont a ha x hx).comp (f := fun x => (a, x)) (by fun_prop)).continuousWithinAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV (eventually_of_mem hU fun y hy => (int y hy).1)
    (int a ha) int'.1 (hd.mono fun x hx y hy => hC (y, x) ⟨hy, hx.1⟩) (integrable_const C)
    (hd.mono fun x hx y hy => hx.2 y (sub hy))).2

end DelsarteLimit
