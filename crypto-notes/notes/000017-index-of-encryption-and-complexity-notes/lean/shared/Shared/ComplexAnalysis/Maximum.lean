import Shared.ComplexAnalysis.Goursat

/-! # The maximum principle

Mathlib has the principle for the modulus of a holomorphic function. It extends to every function that is locally touched
from below by real parts of holomorphic functions. -/

open Filter Topology Set Metric

variable {f : ℂ → ℂ} {K U : Set ℂ} {C : ℝ}

/-- The maximum modulus principle, on a compact set with the boundary `K \ U`. -/
theorem DifferentiableOn.norm_le_of_boundary (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (sub : U ⊆ K) (hK : IsCompact K)
    (cont : ContinuousOn f K) (h : ∀ z ∈ K, z ∉ U → ‖f z‖ ≤ C) : ∀ z ∈ K, ‖f z‖ ≤ C := by
  intro z hz
  by_cases mem : z ∈ U
  · have closure := closure_minimal sub hK.isClosed
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (hK.isBounded.subset sub) ⟨hf, cont.mono closure⟩
      (fun w hw => ?_) (subset_closure mem)
    rw [hU.frontier_eq] at hw
    exact h w (closure hw.1) hw.2
  · exact h z hz mem

/-- The maximum principle for the real part. -/
theorem DifferentiableOn.re_le_of_boundary (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (sub : U ⊆ K) (hK : IsCompact K)
    (cont : ContinuousOn f K) (h : ∀ z ∈ K, z ∉ U → (f z).re ≤ C) : ∀ z ∈ K, (f z).re ≤ C := by
  simpa only [Complex.norm_exp, Real.exp_le_exp] using hf.cexp.norm_le_of_boundary (C := Real.exp C) hU sub hK cont.cexp
    (by simpa only [Complex.norm_exp, Real.exp_le_exp] using h)

/-- The maximum principle for the imaginary part. -/
theorem DifferentiableOn.im_le_of_boundary (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (sub : U ⊆ K) (hK : IsCompact K)
    (cont : ContinuousOn f K) (h : ∀ z ∈ K, z ∉ U → (f z).im ≤ C) : ∀ z ∈ K, (f z).im ≤ C := by
  simpa using (hf.const_mul (-Complex.I)).re_le_of_boundary (C := C) hU sub hK (cont.const_mul _) (by simpa using h)

/-- The real part at the centre of a circle is at most its largest value on the circle. -/
theorem DifferentiableOn.re_le_of_circle {c : ℂ} {r R : ℝ} (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (cont : ContinuousAt f c) (hr : r ∈ Ioo 0 R) (h : ∀ z, ‖z - c‖ = r → (f z).re ≤ C) : (f c).re ≤ C := by
  have disc : DifferentiableOn ℂ f (closedBall c r) :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds c (hr.1.trans hr.2))).1
      ⟨hf, cont⟩).mono (closedBall_subset_ball hr.2)
  exact (disc.mono ball_subset_closedBall).re_le_of_boundary isOpen_ball ball_subset_closedBall (isCompact_closedBall c r)
    disc.continuousOn (fun z hz out => h z (dist_eq_norm z c ▸ le_antisymm hz (not_lt.1 out))) c (mem_closedBall_self hr.1.le)

/-- At `z`, the function `u` is touched from below by the real part of a function that is holomorphic around `z`. -/
def TouchedFromBelow (u : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousAt F z ∧ (F z).re = u z ∧ ∀ᶠ w in 𝓝 z, (F w).re ≤ u w ∧ (w ≠ z → ∃ d, HasDerivAt F d w)

/-- **The maximum principle**, in a form that covers real parts, moduli and logarithms of moduli. -/
theorem IsCompact.le_of_touchedFromBelow {u : ℂ → ℝ} (hK : IsCompact K) (hu : ContinuousOn u K)
    (h : ∀ z ∈ K, C < u z → K ∈ 𝓝 z ∧ TouchedFromBelow u z) : ∀ z ∈ K, u z ≤ C := by
  intro a ha
  by_contra big
  obtain ⟨B, hB⟩ := hK.bddAbove_image Complex.continuous_normSq.continuousOn
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (sub_pos.2 (not_le.1 big)) B
  obtain ⟨z, hz, top⟩ := hK.exists_isMaxOn (f := fun w => u w + ε * Complex.normSq w) ⟨a, ha⟩
    (hu.add (Complex.continuous_normSq.continuousOn.const_mul ε))
  rw [isMaxOn_iff] at top
  obtain ⟨inside, F, cont, touch, below⟩ := h z hz (by
    linarith [top a ha, mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ hz)) hε.le,
      mul_nonneg hε.le (Complex.normSq_nonneg a)])
  obtain ⟨R, hR, near⟩ := Metric.eventually_nhds_iff.1 (below.and inside)
  have lin : Differentiable ℂ fun w => (2 * ε : ℝ) * (starRingEnd ℂ z * (w - z)) := by fun_prop
  have hF : DifferentiableOn ℂ F (ball z R \ {z}) := fun w hw =>
    ((near hw.1).1.2 hw.2).elim fun _ h => h.differentiableAt.differentiableWithinAt
  have := (hF.fun_add lin.differentiableOn).re_le_of_circle (C := u z - ε * (R / 2) ^ 2)
    (cont.add lin.continuous.continuousAt) ⟨half_pos hR, half_lt_self hR⟩ fun w hw => by
      obtain ⟨⟨le, -⟩, mem⟩ := near (show dist w z < R by rw [dist_eq_norm, hw]; exact half_lt_self hR)
      have := top w mem
      rw [← hw, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im] at this ⊢
      linarith
  simp only [sub_self, mul_zero, add_zero, touch] at this
  linarith [show 0 < ε * (R / 2) ^ 2 by positivity]
