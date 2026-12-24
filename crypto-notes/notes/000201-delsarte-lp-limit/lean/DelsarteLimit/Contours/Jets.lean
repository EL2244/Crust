import Shared.ComplexAnalysis.Estimates

/-! # Real holomorphic functions near a real point

The estimates at a saddle have to be uniform, over the terms and over small perturbations of their exponents. So they
are proved for any function with a bound on its first four derivatives in a disc. We call these data a *jet*. -/

open Set Metric Real Filter Topology

namespace DelsarteLimit

/-- Within `r` of the real point `y`, the functions `F 1, F 2, …` are the derivatives of `F 0`. They are real on the
real axis, and `F 0, …, F 4` are bounded by `M`. -/
structure Jet (F : ℕ → ℂ → ℂ) (y r M : ℝ) : Prop where
  hasDerivAt : ∀ i, ∀ q ∈ closedBall (y : ℂ) r, HasDerivAt (F i) (F (i + 1) q) q
  im_eq : ∀ i (s : ℝ), (s : ℂ) ∈ closedBall (y : ℂ) r → (F i s).im = 0
  norm_le : ∀ i ≤ 4, ∀ q ∈ closedBall (y : ℂ) r, ‖F i q‖ ≤ M

variable {F G : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {V : Set ℂ} {y y' r r' M M' θ : ℝ} {v : ℂ}

namespace Jet

theorem mono (h : Jet F y r M) (sub : r' + |y' - y| ≤ r) (le : M ≤ M') : Jet F y' r' M' :=
  have sub : closedBall (y' : ℂ) r' ⊆ closedBall (y : ℂ) r :=
    closedBall_subset_closedBall' (by rwa [Complex.isometry_ofReal.dist_eq])
  ⟨fun i q hq => h.hasDerivAt i q (sub hq), fun i s hs => h.im_eq i s (sub hs),
    fun i hi q hq => (h.norm_le i hi q (sub hq)).trans le⟩

theorem add (hF : Jet F y r M) (hG : Jet G y r M') : Jet (fun i q => F i q + G i q) y r (M + M') :=
  ⟨fun i q hq => (hF.hasDerivAt i q hq).add (hG.hasDerivAt i q hq),
    fun i s hs => by simp [hF.im_eq i s hs, hG.im_eq i s hs],
    fun i hi q hq => norm_add_le_of_le (hF.norm_le i hi q hq) (hG.norm_le i hi q hq)⟩

theorem const_mul (h : Jet F y r M) {c : ℝ} (hc : 0 ≤ c) : Jet (fun i q => c * F i q) y r (c * M) :=
  ⟨fun i q hq => (h.hasDerivAt i q hq).const_mul _, fun i s hs => by simp [h.im_eq i s hs], fun i hi q hq => by
    rw [norm_mul, Complex.norm_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (h.norm_le i hi q hq) hc⟩

/-- Taylor's formula for the `k`-th derivative, with `n` terms. The coefficients are real. -/
theorem taylor (h : Jet F y r M) (k n : ℕ) (hn : k + n ≤ 4) (hv : ‖v‖ ≤ r) :
    ‖F k (y + v) - ∑ i ∈ Finset.range n, ((F (k + i) y).re / i.factorial : ℝ) * v ^ i‖ ≤ M * ‖v‖ ^ n := by
  have real (i) : ((F i y).re : ℂ) = F i y :=
    Complex.ext rfl (h.im_eq i y (mem_closedBall_self ((norm_nonneg v).trans hv))).symm
  simpa only [add_sub_cancel_left, Complex.ofReal_div, real, Complex.ofReal_natCast, Nat.add_zero] using
    Complex.taylor_of_hasDerivAt (F := fun i => F (k + i)) (z := y + v) (fun i => h.hasDerivAt (k + i)) n
      (h.norm_le _ hn) (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])

theorem taylor_re (h : Jet F y r M) (k n : ℕ) (hn : k + n ≤ 4) (hv : ‖v‖ ≤ r) :
    |(F k (y + v)).re - ∑ i ∈ Finset.range n, (F (k + i) y).re / i.factorial * (v ^ i).re| ≤ M * ‖v‖ ^ n := by
  simpa only [Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul] using
    (Complex.abs_re_le_norm _).trans (h.taylor k n hn hv)

end Jet

/-- An open set that contains `[0, 1]` contains a tube around it. -/
theorem exists_tube (hV : IsOpen V) (h : ∀ y ∈ Icc (0 : ℝ) 1, (y : ℂ) ∈ V) :
    ∃ r > 0, ∀ y ∈ Icc (0 : ℝ) 1, closedBall (y : ℂ) r ⊆ V := by
  obtain ⟨r, hr, sub⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open hV (image_subset_iff.2 h)
  exact ⟨r, hr, fun y hy => (closedBall_subset_cthickening (mem_image_of_mem _ hy) r).trans sub⟩

theorem hasDerivAt_iteratedDeriv (hf : DifferentiableOn ℂ f V) (hV : IsOpen V) (i : ℕ) {q : ℂ} (hq : q ∈ V) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f q) q := by
  rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
  exact ((hf.analyticOnNhd hV).iterated_deriv i q hq).differentiableAt.hasDerivAt

/-- A function that is real on the real axis has real derivatives there. -/
theorem im_iteratedDeriv (hf : DifferentiableOn ℂ f V) (hV : IsOpen V) (real : ∀ s : ℝ, (s : ℂ) ∈ V → (f s).im = 0)
    (i : ℕ) : ∀ s : ℝ, (s : ℂ) ∈ V → (iteratedDeriv i f s).im = 0 := by
  induction i with
  | zero => rwa [iteratedDeriv_zero]
  | succ i ih =>
    intro s hs
    have zero := ((hV.preimage Complex.continuous_ofReal).eventually_mem hs).mono ih
    exact (hasDerivAt_iteratedDeriv hf hV i hs).im_of_complex.unique ((hasDerivAt_const s 0).congr_of_eventuallyEq zero)

/-- By Cauchy's estimates, a bound on a function near `[0, 1]` gives it a jet at every point of `[0, 1]`, with a
proportional bound. -/
theorem exists_jet_of_bound (hV : IsOpen V) (h : ∀ y ∈ Icc (0 : ℝ) 1, (y : ℂ) ∈ V) :
    ∃ r > 0, ∃ B > 0, ∀ (f : ℂ → ℂ) θ, DifferentiableOn ℂ f V → (∀ s : ℝ, (s : ℂ) ∈ V → (f s).im = 0) →
      (∀ q ∈ V, ‖f q‖ ≤ θ) → ∀ y ∈ Icc (0 : ℝ) 1, Jet (iteratedDeriv · f) y r (B * θ) := by
  obtain ⟨R, hR, tube⟩ := exists_tube hV h
  obtain ⟨r, hr, small⟩ := exists_between (lt_min (half_pos hR) zero_lt_one)
  rw [lt_min_iff] at small
  refine ⟨r, hr, Nat.factorial 4 / r ^ 4, by positivity, fun f θ hf real bound y hy => ?_⟩
  have disc {q} (hq : q ∈ closedBall (y : ℂ) r) : closedBall q r ⊆ V :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans (tube y hy)
  have sub := disc (mem_closedBall_self hr.le)
  refine ⟨fun i q hq => hasDerivAt_iteratedDeriv hf hV i (sub hq),
    fun i s hs => im_iteratedDeriv hf hV real i s (sub hs), fun i hi q hq => ?_⟩
  have θ₀ : 0 ≤ θ := (norm_nonneg _).trans (bound _ (h y hy))
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr (hf.diffContOnCl_ball (disc hq))
    fun z hz => bound z (disc hq (sphere_subset_closedBall hz))).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_of_le_one hr.le small.2.le hi)

end DelsarteLimit
