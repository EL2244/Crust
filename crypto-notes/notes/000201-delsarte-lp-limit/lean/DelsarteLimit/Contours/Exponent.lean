import DelsarteLimit.Contours.Jets
import DelsarteLimit.Sheet.RealAxis

/-! # The exponent of a term near its saddle

Along the real axis a light term has a minimum at its saddle. The second derivative there is positive, except for the
limiting weight, whose saddle is the corner. There it is the third derivative that does not vanish. -/

noncomputable section

open Set Metric Real Filter Topology

namespace DelsarteLimit

/-- A function that is positive on `[0, 1]` has a logarithm near `[0, 1]`, and that has a jet at every point. -/
theorem Regular.exists_jet_log {ρ : ℝ} {P : ℂ → ℂ} (hP : Regular ρ P) (hρ : 0 < ρ)
    (pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (P s).re) : ∃ r > 0, ∃ M, ∀ y ∈ Icc (0 : ℝ) 1,
      Jet (iteratedDeriv · fun q => Complex.log (P q)) y r M ∧ ∀ q ∈ closedBall (y : ℂ) r, P q ≠ 0 := by
  have cont {s : ℝ} (hs : s ∈ Icc 0 1) : ContinuousAt (fun q => Complex.log (P q)) s :=
    (continuousAt_clog (.inl (pos s hs))).comp (hP.continuousAt hρ hs)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn (f := fun s : ℝ => Complex.log (P s))
    fun s hs => ((cont hs).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  -- On some open set around `[0, 1]`, the logarithm is holomorphic, real and bounded.
  let W := {q | q ∈ extendedHalfDisc ρ ∧ 0 < (P q).re ∧ ‖Complex.log (P q)‖ ≤ C + 1}
  have mem (s : ℝ) (hs : s ∈ Icc 0 1) : (s : ℂ) ∈ interior W := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [isOpen_extendedHalfDisc.mem_nhds (ofReal_mem_extendedHalfDisc hρ hs),
      ((Complex.continuous_re.tendsto _).comp (hP.continuousAt hρ hs)).eventually_const_lt (pos s hs),
      (cont hs).tendsto.norm.eventually_le_const ((hC s hs).trans_lt (lt_add_one C))] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have good {q} (hq : q ∈ interior W) : q ∈ W := interior_subset hq
  have holomorphic : DifferentiableOn ℂ (fun q => Complex.log (P q)) (interior W) :=
    (hP.differentiableOn.mono fun q (hq : q ∈ interior W) => (good hq).1).clog fun q hq => .inl (good hq).2.1
  have real (s : ℝ) (hs : (s : ℂ) ∈ interior W) : (Complex.log (P s)).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    exact ⟨(good hs).2.1.le, hP.im_eq_zero s (good hs).1⟩
  obtain ⟨r, hr, B, -, jet⟩ := exists_jet_of_bound isOpen_interior mem
  obtain ⟨r', hr', tube⟩ := exists_tube isOpen_interior mem
  refine ⟨min r r', lt_min hr hr', B * (C + 1), fun y hy => ⟨?_, fun q hq => ?_⟩⟩
  · exact (jet _ (C + 1) holomorphic real (fun q hq => (good hq).2.2) y hy).mono (by simp) le_rfl
  · exact Complex.ne_zero_of_re_pos (good (tube y hy (closedBall_subset_closedBall (min_le_right _ _) hq))).2.1

/-- Every point of `[0, 1]` can be approached from within `[0, 1]`. -/
theorem neBot_approach {s : ℝ} (hs : s ∈ Icc 0 1) : (𝓝[Icc 0 1 \ {s}] s).NeBot :=
  accPt_principal_iff_nhdsWithin.1 (uniqueDiffOn_Icc_zero_one s hs).accPt

namespace Sheet

variable (U : Sheet) (e : Edge) {x s : ℝ}

/-- The `i`-th derivative of the complex exponent of the monomial of relative weight `x`. -/
def exponent (x : ℝ) (i : ℕ) (q : ℂ) : ℂ :=
  (1 - x : ℝ) * iteratedDeriv i (fun q => Complex.log (U.P₀ e q)) q +
    x * iteratedDeriv i (fun q => Complex.log (U.P₁ e q)) q

/-- The `i`-th derivative at the saddle. -/
def saddleDeriv (i : ℕ) (x : ℝ) : ℝ := (U.exponent e x i (U.saddle e x)).re

theorem re_exponent_zero (x : ℝ) (q : ℂ) : (U.exponent e x 0 q).re = U.height e x q := by
  simp [exponent, height, Complex.log_re]

theorem re_P₀_pos_of_real (hs : s ∈ Icc 0 1) : 0 < (U.P₀ e s).re := by
  have := U.P₁_pos e.other s hs
  rw [U.P₁_other, Complex.re_ofReal_mul, Complex.sub_re] at this
  nlinarith [U.P₁_pos e s hs, rpow_pos_of_pos zero_lt_two (-U.rate e)]

/-- One radius and one bound serve for the jets of all the exponents, at all real points. -/
theorem exists_jet : ∃ r > 0, ∃ M > 0, ∀ y ∈ Icc (0 : ℝ) 1, (∀ x ∈ Icc 0 1, Jet (U.exponent e x) y r M) ∧
    ∀ q ∈ closedBall (y : ℂ) r, U.P₀ e q ≠ 0 ∧ U.P₁ e q ≠ 0 := by
  obtain ⟨r₀, hr₀, M₀, h₀⟩ := (U.regular₀ e).exists_jet_log U.ρ_pos fun _ => U.re_P₀_pos_of_real e
  obtain ⟨r₁, hr₁, M₁, h₁⟩ := (U.regular₁ e).exists_jet_log U.ρ_pos (U.P₁_pos e)
  obtain ⟨M, hM, le₀, le₁⟩ : ∃ M > (0 : ℝ), M₀ ≤ M ∧ M₁ ≤ M := ⟨max 1 (max M₀ M₁), by simp, by simp, by simp⟩
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, M, hM, fun y hy => ⟨fun x hx => ?_, fun q hq => ?_⟩⟩
  · have j₀ := (h₀ y hy).1.mono (y' := y) (r' := min r₀ r₁) (by simp) le₀
    have j₁ := (h₁ y hy).1.mono (y' := y) (r' := min r₀ r₁) (by simp) le₁
    exact ((j₀.const_mul (sub_nonneg.2 hx.2)).add (j₁.const_mul hx.1)).mono (by simp) (by linarith)
  · exact ⟨(h₀ y hy).2 q (closedBall_subset_closedBall (min_le_left _ _) hq),
      (h₁ y hy).2 q (closedBall_subset_closedBall (min_le_right _ _) hq)⟩

theorem light_mem_unit (hx : x ∈ Icc 0 (U.dist e)) : x ∈ Icc 0 1 := ⟨hx.1, by linarith [hx.2, (U.dist_mem e).2]⟩

theorem hasDerivAt_exponent (i : ℕ) (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun s : ℝ => (U.exponent e x i s).re) (U.exponent e x (i + 1) s).re s := by
  obtain ⟨r, hr, M, -, h⟩ := U.exists_jet e
  exact (((h s hs).1 x hx).hasDerivAt i _ (mem_closedBall_self hr.le)).real_of_complex

/-- The first derivative on the real axis. For a `B`-term this is the paper's `(x - J) / t`, times `dt / dq`. -/
theorem exponent_one (x : ℝ) (hs : s ∈ Icc 0 1) :
    U.exponent e x 1 s = ((x - U.saddleWeight e s) * U.slope e s : ℝ) := by
  rw [exponent, iteratedDeriv_one, iteratedDeriv_one,
    ((U.hasDerivAt₀ e s hs).clog (.inl (U.re_P₀_pos_of_real e hs))).deriv,
    ((U.hasDerivAt₁ e s hs).clog (.inl (U.P₁_pos e s hs))).deriv,
    mul_div_cancel_right₀ _ (U.P₀_ne_zero e (ofReal_mem_quarter hs)),
    mul_div_cancel_right₀ _ (U.P₁_ne_zero e _ (ofReal_mem_quarter hs))]
  push_cast
  ring

theorem continuousOn_slope : ContinuousOn (U.slope e) (Icc 0 1) :=
  ((HasDerivAt.continuousOn fun _ => U.hasDerivAt_exponent e (x := 1) 1 (by simp)).sub
    (HasDerivAt.continuousOn fun _ => U.hasDerivAt_exponent e (x := 0) 1 (by simp))).congr fun s hs => by
      show _ = (U.exponent e 1 1 s).re - (U.exponent e 0 1 s).re
      rw [U.exponent_one e 1 hs, U.exponent_one e 0 hs, Complex.ofReal_re, Complex.ofReal_re]
      ring

theorem continuousOn_saddleDeriv (i : ℕ) : ContinuousOn (U.saddleDeriv e i) (Icc 0 (U.dist e)) := by
  have h (y : ℝ) (hy : y ∈ Icc 0 1) : ContinuousOn (fun x => (U.exponent e y i (U.saddle e x)).re) (Icc 0 (U.dist e)) :=
    (HasDerivAt.continuousOn fun _ => U.hasDerivAt_exponent e i hy).comp (U.continuousOn_saddle e)
      fun _ => U.saddle_mem e
  have : ContinuousOn
      (fun x => (1 - x) * (U.exponent e 0 i (U.saddle e x)).re + x * (U.exponent e 1 i (U.saddle e x)).re) _ :=
    ((continuousOn_const.sub continuousOn_id).mul (h 0 (by simp))).add (continuousOn_id.mul (h 1 (by simp)))
  exact this.congr fun x _ => by simp [saddleDeriv, exponent]

/-- The second derivative at the saddle comes from differentiating the factor that vanishes there. -/
theorem saddleDeriv_two {d : ℝ} (hx : x ∈ Icc 0 (U.dist e)) (hd : HasDerivAt (U.saddleWeight e) d (U.saddle e x)) :
    U.saddleDeriv e 2 x = -d * U.slope e (U.saddle e x) := by
  have hs := U.saddle_mem e hx
  have := neBot_approach hs
  refine tendsto_nhds_unique_of_eventuallyEq
    (hasDerivWithinAt_iff_tendsto_slope.1 (U.hasDerivAt_exponent e 1 (U.light_mem_unit e hx) hs).hasDerivWithinAt)
    ((hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt).neg.mul
      ((U.continuousOn_slope e _ hs).mono sdiff_subset).tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with t ⟨ht, _⟩
  simp only [slope_def_field, U.exponent_one e x hs, U.exponent_one e x ht, Complex.ofReal_re,
    U.saddleWeight_saddle e hx]
  ring

/-- Below the limiting weight, the saddle is nondegenerate. -/
theorem saddleDeriv_two_pos (hx : x ∈ Ico 0 (U.dist e)) : 0 < U.saddleDeriv e 2 x := by
  have hx' := Ico_subset_Icc_self hx
  obtain ⟨d, hd, pos⟩ := U.saddleWeight_deriv e _ (U.saddle_mem e hx') fun h =>
    hx.2.ne (by rw [← U.saddleWeight_saddle e hx', h, U.saddleWeight_corner])
  have := mul_neg_of_pos_of_neg pos (U.slope_neg e _ (U.saddle_mem e hx'))
  rw [mul_mul_mul_comm, e.dir_mul_self] at this
  linarith [U.saddleDeriv_two e hx' hd]

/-- At the limiting weight, the saddle is degenerate. -/
theorem saddleDeriv_two_dist : U.saddleDeriv e 2 (U.dist e) = 0 := by
  have flat : HasDerivAt (U.saddleWeight e) 0 (U.saddle e (U.dist e)) := by
    rw [saddle_dist]; exact U.saddleWeight_deriv_corner e
  simp [U.saddleDeriv_two e ⟨(U.dist_mem e).1.le, le_rfl⟩ flat]

/-- So near the corner, the first derivative of the exponent of the limiting weight is nearly a quadratic. -/
theorem exponent_one_near_corner : ∃ r > 0, ∃ M, ∀ t ∈ Icc (0 : ℝ) 1, |t - e.corner| ≤ r →
    |(U.dist e - U.saddleWeight e t) * U.slope e t - U.saddleDeriv e 3 (U.dist e) / 2 * (t - e.corner) ^ 2| ≤
      M * ((t - e.corner) ^ 2 * |t - e.corner|) := by
  obtain ⟨r, hr, M, -, jets⟩ := U.exists_jet e
  refine ⟨r, hr, M, fun t ht near => ?_⟩
  have two := U.saddleDeriv_two_dist e
  rw [saddleDeriv, saddle_dist] at two ⊢
  have jet := (jets _ e.corner_mem).1 _ (U.light_mem_unit e ⟨(U.dist_mem e).1.le, le_rfl⟩)
  have taylor := jet.taylor_re (v := (t - e.corner : ℝ)) 1 3 le_rfl (by rwa [Complex.norm_real])
  rw [← Complex.ofReal_add, add_sub_cancel, U.exponent_one e _ ht, Complex.norm_real, Real.norm_eq_abs, pow_succ _ 2,
    sq_abs] at taylor
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, ← Complex.ofReal_pow, Complex.ofReal_re, Nat.add_zero,
    Nat.reduceAdd, two, U.exponent_one e _ e.corner_mem, U.saddleWeight_corner, sub_self, zero_mul, zero_div, zero_add,
    Nat.factorial_two, Nat.cast_ofNat] using taylor

/-- The third derivative at the degenerate saddle is not zero, since the saddle weight has a nondegenerate maximum. -/
theorem saddleDeriv_three_dist : e.dir * U.saddleDeriv e 3 (U.dist e) < 0 := by
  obtain ⟨r, hr, M, taylor⟩ := U.exponent_one_near_corner e
  obtain ⟨c, hc, gap⟩ := U.saddleWeight_le e
  have := neBot_approach e.corner_mem
  have small : Tendsto (fun t => |t - e.corner|) (𝓝[Icc 0 1 \ {e.corner}] e.corner) (𝓝 0) :=
    (tendsto_norm_sub_self e.corner).mono_left nhdsWithin_le_nhds
  -- Compare the two quadratics at a point `t`, and let `t` tend to the corner.
  have compare : ∀ᶠ t in 𝓝[Icc 0 1 \ {e.corner}] e.corner,
      e.dir * U.saddleDeriv e 3 (U.dist e) / 2 ≤ c * (e.dir * U.slope e t) + M * |t - e.corner| := by
    filter_upwards [self_mem_nhdsWithin, small.eventually_le_const hr] with t ⟨ht, ne⟩ near
    obtain ⟨lower, upper⟩ := abs_le.1 (taylor t ht near)
    have : t - e.corner ≠ 0 := sub_ne_zero.2 ne
    have product := mul_nonneg (sub_nonneg.2 (gap t ht)) (neg_nonneg.2 (U.slope_neg e t ht).le)
    refine le_of_mul_le_mul_right ?_ (show 0 < (t - e.corner) ^ 2 by positivity)
    obtain d | d : e.dir = 1 ∨ e.dir = -1 := by cases e <;> simp [Edge.dir]
    all_goals rw [d] at product ⊢; linarith
  have slope := ((U.continuousOn_slope e _ e.corner_mem).mono (sdiff_subset (t := {e.corner}))).tendsto
  have limit := ge_of_tendsto (((slope.const_mul e.dir).const_mul c).add (small.const_mul M)) compare
  linarith [mul_neg_of_pos_of_neg hc (U.slope_neg e _ e.corner_mem)]

end Sheet

end DelsarteLimit
