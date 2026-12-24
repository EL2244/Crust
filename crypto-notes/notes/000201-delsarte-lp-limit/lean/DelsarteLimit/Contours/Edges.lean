import DelsarteLimit.Contours.Paths

/-! # The edges as paths of integration

Each edge leads from its corner to the cut, and has length at most `2`. -/

open Set Real

namespace DelsarteLimit

variable {σ a b θ φ K : ℝ} {f : ℂ → ℂ} {q : ℂ} (e : Edge)

/-- The frequency runs along an edge with speed at most `1`. -/
theorem Edge.exists_hasDerivAt_path (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : ∃ v, HasDerivAt e.path v θ ∧ ‖v‖ ≤ 1 := by
  have mem : θ ∈ Icc 0 (π / 2) := ⟨hθ.1, hθ.2.trans e.maxFreq_le⟩
  cases e
  · exact ⟨_, ((hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I).cexp, by simp⟩
  · have pos := cos_half_pos mem
    have half := (hasDerivAt_tan pos.ne').comp (h := (· / 2)) θ ((hasDerivAt_id' θ).div_const 2)
    refine ⟨_, half.ofReal_comp.mul_const Complex.I, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by positivity), one_div_mul_eq_div,
      div_le_one (by positivity), cos_sq, mul_div_cancel₀ _ two_ne_zero]
    linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, mem.1], mem.2⟩]

theorem Edge.continuousOn_path_freq : ContinuousOn e.path (Icc 0 (e.maxFreq σ)) := fun _ hθ =>
  (e.exists_hasDerivAt_path hθ).choose_spec.1.continuousAt.continuousWithinAt

/-- The only real point of an edge is its corner. -/
theorem Edge.path_mem_region (corner : e.corner ∈ Icc a b) (hθ : θ ∈ Icc 0 (e.maxFreq σ)) : e.path θ ∈ region a b := by
  have mem := e.path_mem_quarter hθ
  refine ⟨mem, fun real => ?_⟩
  suffices (e.path θ).re = e.corner by rwa [this]
  cases e
  · exact (abs_of_nonneg mem.1).symm.trans ((Complex.abs_re_eq_norm.2 real).trans (Complex.norm_exp_ofReal_mul_I θ))
  · exact (Complex.mul_I_re _).trans neg_zero

theorem Edge.path_maxFreq_mem_cut (hσ : σ ∈ Ioc 0 1) : e.path (e.maxFreq σ) ∈ cut σ := by
  cases e
  · simpa [path, maxFreq, cut] using hσ.2
  · rw [path, tan_half_maxFreq hσ]
    simpa [cut] using hσ.2

/-- Every point of the slit stands for a frequency. -/
theorem exists_freq_of_slit (hσ : σ ∈ Ioc 0 1) (re : q.re = 0) (im : q.im ∈ Icc 0 σ) :
    ∃ θ ∈ Icc 0 (Edge.outer.maxFreq σ), Edge.outer.path θ = q := by
  have e (θ) : (Edge.outer.path θ).im = tan (θ / 2) := (Complex.mul_I_im _).trans (Complex.ofReal_re _)
  obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc (f := fun θ => (Edge.outer.path θ).im) (Edge.outer.maxFreq_pos hσ.1).le
    (Complex.continuous_im.comp_continuousOn Edge.outer.continuousOn_path_freq)
    (by simpa only [e, Edge.tan_half_maxFreq hσ, zero_div, tan_zero] using im)
  exact ⟨θ, hθ, Complex.ext (by rw [re, Edge.path, Complex.mul_I_re, Complex.ofReal_im, neg_zero]) h⟩

/-- Above the real axis, the boundary of the quarter disc consists of the cut and the two edges. -/
theorem boundary_cases (hσ : σ ∈ Ioc 0 1) (hq : q ∈ quarter) (pos : 0 < q.im) :
    q ∈ openQuarter ∨ q ∈ cut σ ∨ ∃ e : Edge, ∃ θ ∈ Icc 0 (e.maxFreq σ), e.path θ = q := by
  rcases hq.1.eq_or_lt with re | re
  · rcases le_total σ q.im with h | h
    · exact .inr (.inl ⟨re.symm, h, (Complex.im_le_norm q).trans hq.2.2⟩)
    · exact .inr (.inr ⟨.outer, exists_freq_of_slit hσ re.symm ⟨pos.le, h⟩⟩)
  rcases hq.2.2.eq_or_lt with one | lt
  · exact .inr (.inr ⟨.inner, q.arg, ⟨Complex.arg_nonneg_iff.2 pos.le, Complex.arg_le_pi_div_two_iff.2 (.inl re.le)⟩,
      by simpa [one, Edge.path] using Complex.norm_mul_exp_arg_mul_I q⟩)
  · exact .inl ⟨⟨re, lt⟩, pos⟩

/-- From any of its points, an edge leads to the cut. -/
theorem Integrand.abs_fluxFrom_path_le (hf : Integrand σ a b f) (hσ : σ ∈ Ioc 0 1) (corner : e.corner ∈ Icc a b)
    (hφ : φ ∈ Icc 0 (e.maxFreq σ)) (h : ∀ θ ∈ Icc φ (e.maxFreq σ), ‖f (e.path θ)‖ ≤ K) :
    |fluxFrom σ f (e.path φ)| ≤ 2 * K := by
  have sub : Icc φ (e.maxFreq σ) ⊆ Icc 0 (e.maxFreq σ) := Icc_subset_Icc_left hφ.1
  choose! v smooth slow using fun θ hθ => e.exists_hasDerivAt_path (θ := θ) (sub hθ)
  have bound := hf.abs_fluxFrom_sub_le hσ hφ.2 (fun _ hθ => e.path_mem_region corner (sub hθ)) smooth
    fun θ hθ => (mul_le_of_le_one_right (norm_nonneg _) (slow θ hθ)).trans (h θ hθ)
  rw [hf.fluxFrom_cut hσ (e.path_maxFreq_mem_cut hσ), zero_sub, abs_neg, mul_comm] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith [e.maxFreq_le (σ := σ), pi_le_four, hφ.1])
    ((norm_nonneg _).trans (h φ ⟨le_rfl, hφ.2⟩)))

/-- Each edge is a path from the real axis to the cut. -/
theorem Integrand.abs_fluxFrom_corner_le (hf : Integrand σ a b f) (hσ : σ ∈ Ioc 0 1) (corner : e.corner ∈ Icc a b)
    (h : ∀ θ ∈ Icc 0 (e.maxFreq σ), ‖f (e.path θ)‖ ≤ K) : |fluxFrom σ f e.corner| ≤ 2 * K := by
  rw [← e.path_zero]
  exact hf.abs_fluxFrom_path_le e hσ corner ⟨le_rfl, (e.maxFreq_pos hσ.1).le⟩ h

end DelsarteLimit
