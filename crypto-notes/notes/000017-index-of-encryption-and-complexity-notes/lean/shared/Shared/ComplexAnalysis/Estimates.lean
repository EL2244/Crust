import Shared.ComplexAnalysis.Maximum

/-! # Estimates for holomorphic functions

Bounds on the difference quotients of a bounded function, and on the remainder in Taylor's formula. The constants are not
the best possible. -/

open Filter Topology Set Metric

variable {f : ℂ → ℂ} {U : Set ℂ} {c z : ℂ} {r M : ℝ}

/-- Taylor's formula, for a function `F 0` with successive derivatives `F 1, F 2, …`. -/
theorem Complex.taylor_of_hasDerivAt {F : ℕ → ℂ → ℂ} (hF : ∀ i, ∀ w ∈ closedBall c r, HasDerivAt (F i) (F (i + 1) w) w)
    (n : ℕ) (h : ∀ w ∈ closedBall c r, ‖F n w‖ ≤ M) (hz : z ∈ closedBall c r) :
    ‖F 0 z - ∑ i ∈ Finset.range n, F i c / i.factorial * (z - c) ^ i‖ ≤ M * ‖z - c‖ ^ n := by
  induction n generalizing F z with
  | zero => simpa using h z hz
  | succ n ih =>
    have M₀ : 0 ≤ M := (norm_nonneg _).trans (h z hz)
    have sub : closedBall c (dist z c) ⊆ closedBall c r := closedBall_subset_closedBall hz
    have term (i : ℕ) (w : ℂ) : HasDerivAt (fun w => F (i + 1) c / (i + 1).factorial * (w - c) ^ (i + 1))
        (F (i + 1) c / i.factorial * (w - c) ^ i) w := by
      differentiate
      have : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, sub_zero]
      field_simp
    have := (convex_closedBall c (dist z c)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * ‖z - c‖ ^ n)
      (fun w hw => ((hF 0 w (sub hw)).fun_sub (HasDerivAt.fun_sum (u := .range n) fun i _ => term i w)).hasDerivWithinAt)
      (fun w hw => (ih (F := fun i => F (i + 1)) (fun i => hF (i + 1)) h (sub hw)).trans (by
        have : ‖w - c‖ ≤ ‖z - c‖ := by simpa only [mem_closedBall, dist_eq_norm] using hw
        gcongr))
      (mem_closedBall_self dist_nonneg) (mem_closedBall.2 le_rfl)
    rw [Finset.sum_range_succ', ← sub_sub, pow_succ ‖z - c‖, ← mul_assoc]
    simpa using this

namespace DifferentiableOn

/-- The singularity of a difference quotient is removable. -/
protected theorem dslope (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (c : ℂ) : DifferentiableOn ℂ (dslope f c) U := by
  by_cases hc : c ∈ U
  · exact (Complex.differentiableOn_dslope (hU.mem_nhds hc)).2 hf
  · exact (differentiableOn_dslope_of_notMem hc).2 hf

/-- Schwarz's lemma, on a closed disc. -/
theorem norm_dslope_le (hf : DifferentiableOn ℂ f (closedBall c r)) (hr : 0 < r) (h : ∀ z ∈ closedBall c r, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall c r, ‖dslope f c z‖ ≤ 2 * M / r := by
  have d := (Complex.differentiableOn_dslope (closedBall_mem_nhds c hr)).2 hf
  refine (d.mono ball_subset_closedBall).norm_le_of_boundary isOpen_ball ball_subset_closedBall (isCompact_closedBall c r)
    d.continuousOn fun z hz out => ?_
  have e : Dist.dist z c = r := le_antisymm hz (not_lt.1 out)
  rw [le_div_iff₀' hr, ← e, dist_eq_norm, ← norm_smul, sub_smul_dslope]
  linarith [_root_.norm_sub_le (f z) (f c), h z hz, h c (mem_closedBall_self hr.le)]

theorem norm_deriv_le (hf : DifferentiableOn ℂ f (closedBall c r)) (hr : 0 < r) (h : ∀ z ∈ closedBall c r, ‖f z‖ ≤ M) :
    ‖_root_.deriv f c‖ ≤ 2 * M / r :=
  dslope_same f c ▸ hf.norm_dslope_le hr h c (mem_closedBall_self hr.le)

protected theorem norm_sub_le (hf : DifferentiableOn ℂ f (closedBall c r)) (hr : 0 < r) (h : ∀ z ∈ closedBall c r, ‖f z‖ ≤ M)
    (hz : z ∈ closedBall c r) : ‖f z - f c‖ ≤ 2 * M / r * ‖z - c‖ := by
  rw [← sub_smul_dslope, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.norm_dslope_le hr h z hz) (norm_nonneg _)

theorem iterate_deriv (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (n : ℕ) : DifferentiableOn ℂ (_root_.deriv^[n] f) U :=
  ((hf.analyticOnNhd hU).iterated_deriv n).differentiableOn

/-- Taylor's formula, from a bound on the `n`-th derivative. -/
theorem taylor (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (sub : closedBall c r ⊆ U) (n : ℕ)
    (h : ∀ w ∈ closedBall c r, ‖_root_.deriv^[n] f w‖ ≤ M) (hz : z ∈ closedBall c r) :
    ‖f z - ∑ i ∈ Finset.range n, _root_.deriv^[i] f c / i.factorial * (z - c) ^ i‖ ≤ M * ‖z - c‖ ^ n :=
  Complex.taylor_of_hasDerivAt (F := fun i => _root_.deriv^[i] f) (fun i w hw => by
    simpa only [Function.iterate_succ_apply'] using (hf.iterate_deriv hU i).hasDerivAt (hU.mem_nhds (sub hw))) n h hz

end DifferentiableOn
