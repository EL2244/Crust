import DelsarteLimit.Sheet.Properties
import DelsarteLimit.Sheet.OtherEdge
import DelsarteLimit.Curve.Elias

/-! # The sheet of modulus `k` exists (Proposition 7.1)

This file collects the construction, which has four steps.

* `Radical`, `Average` and `Gradient` define one function `φ'` on the quarter disc.
* `Weights` and `BoundaryValues` show that it solves the boundary value problem of Section 8: `J` is real on the circle
  and `S` on the slit. So its primitive `φ` meets the two ceilings (`Primitive`).
* `RealGradient` and `SaddleWeights` follow it along the real axis, and `Position` shows that the ring lies in the unit
  disc.
* `Pairs` builds the terms of the MacWilliams identity from `φ`, and `Edges` and `OtherEdge` evaluate them on the
  boundary. -/

noncomputable section

open Set Real

namespace DelsarteLimit

open Construction

variable {k σ : ℝ}

/-- The sheet whose slit has length `σ`. -/
def Construction.sheet (hσ : σ ∈ Ioc 0 1) : Sheet :=
  have hk := modulus_mem hσ
  { σ := σ
    σ_mem := hσ
    ρ := modulus σ / 4
    ρ_pos := by linarith [hk.1]
    rate := sideRate (modulus σ)
    rate_add e := by cases e <;> simp [sideRate, Edge.other]
    dist := sideDist (modulus σ)
    dist_mem := sideDist_mem hk
    P₀ := P₀ (modulus σ)
    P₁ := P₁ (modulus σ)
    regular₀ := regular_P₀ hk
    regular₁ := regular_P₁ hk
    P₀_other := P₀_other _
    P₁_other := P₁_other _
    P₁_ne_zero e _ := P₁_ne_zero hk e
    norm_le e _ := norm_P₁_le hσ e
    P₁_pos e _ := P₁_pos hk e
    phase := (φ (modulus σ) Complex.I).im
    on_cut _ := pair_on_cut hσ
    turn q := Complex.log (radical (modulus σ) q + 2 * q)
    regular_turn := regular_log_radical_add hk
    turn_cut _ := log_radical_add_on_cut hσ
    edgeWeight := edgeWeight (modulus σ)
    edgeWeight_continuousOn := continuousOn_edgeWeight hσ
    edgeWeight_strictMonoOn := strictMonoOn_edgeWeight hσ
    edgeWeight_zero := edgeWeight_zero hk
    edgeWeight_le e := edgeWeight_le hk _ e
    norm_on_edge e θ hθ := by
      obtain ⟨u, norm, eq, -⟩ := pair_on_edge hσ hθ
      rw [eq, norm_mul, norm, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (by linarith [edgeWeight_le hk θ e])]
    ratio_on_edge e θ hθ := by
      obtain ⟨u, -, h₀, h₁⟩ := pair_on_edge hσ hθ
      have ne : 1 - (edgeWeight (modulus σ) e θ : ℂ) ≠ 0 :=
        Complex.ne_zero_of_re_pos (by simp; linarith [edgeWeight_le hk θ e])
      rw [h₀, h₁]
      push_cast
      field_simp
    antitoneOn_other e x hx := by
      simpa only [e.other_other] using antitoneOn_height (e := e.other) hσ (x := x) (by rwa [e.other_other])
    saddleWeight := saddleWeight (modulus σ)
    slope := Construction.slope (modulus σ)
    hasDerivAt₀ e _ := hasDerivAt_P₀ hk e
    hasDerivAt₁ e _ := hasDerivAt_P₁ hk e
    slope_neg e _ := dir_mul_slope_neg hk e
    saddleWeight_other e := by cases e <;> simp [saddleWeight, Edge.other, Edge.corner]
    saddleWeight_corner e := by
      cases e <;> simp [saddleWeight, Edge.corner, sideDist, realSlope_at_zero hk, realSlope_at_one hk]
    saddleWeight_deriv e x hx ne := by
      refine ⟨_, hasDerivAt_saddleWeight hk hx.1 e, ?_⟩
      cases e
      · exact mul_pos one_pos (saddleWeight'_inner_pos hk ⟨hx.1, hx.2.lt_of_ne ne⟩)
      · exact mul_pos_of_neg_of_neg neg_one_lt_zero (saddleWeight'_outer_neg hk ⟨hx.1.lt_of_ne' ne, hx.2⟩)
    saddleWeight_deriv_corner e := by
      refine (hasDerivAt_saddleWeight hk e.corner_mem.1 e).congr_deriv ?_
      cases e
      · simp [Edge.corner, saddleWeight'_inner hk zero_le_one]
      · simp [Edge.corner, saddleWeight', curvature_zero hk]
    saddleWeight_le e := by
      cases e
      exacts [saddleWeight_inner_le hk, saddleWeight_outer_le hk] }

/-- The sheet of modulus `k` has the distances and the rate of the curve. The outer edge ends at frequency `arcsin k`
and weight `1/2`, and the inner edge at weight `J₁`. Both weights lie beyond the Elias–Bassalygo distance, which is
part of Lemma 13.2. -/
theorem exists_sheet (hk : k ∈ Ioc 0 1) :
    ∃ U : Sheet, U.dist .inner = alpha k ∧ U.dist .outer = beta k ∧ U.rate .outer = rate k ∧
      Edge.outer.maxFreq U.σ = arcsin k ∧ U.edgeWeight .outer (Edge.outer.maxFreq U.σ) = 1 / 2 ∧
      U.edgeWeight .inner (Edge.inner.maxFreq U.σ) = 1 / 2 - √(1 - k ^ 2) * ellipticK k / π ∧
      ∀ e, BeyondElias (U.rate e) (U.edgeWeight e (e.maxFreq U.σ)) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_modulus_eq hk
  refine ⟨sheet hσ, rfl, rfl, rfl, rfl, edgeWeight_outer_top hσ,
    (edgeWeight_inner_top _ σ).trans (topWeight_eq hk), fun e => ?_⟩
  show BeyondElias (sideRate (modulus σ) e) (edgeWeight (modulus σ) e (e.maxFreq σ))
  cases e
  · rw [edgeWeight_inner_top]
    exact beyondElias_topWeight hk
  · rw [edgeWeight_outer_top hσ]
    exact beyondElias_half hk

/-- The same function `φ` has the properties that the erasure needs. -/
theorem nonempty_dualSheet (hk : k ∈ Ioc 0 1) : Nonempty (DualSheet (rate k) (alpha k) (beta k)) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_modulus_eq hk
  have height {q : ℂ} (hq : q ∈ quarter) : q.im ∈ Icc 0 1 := ⟨hq.2.1, (Complex.im_le_norm q).trans hq.2.2⟩
  exact ⟨{
    σ := σ
    σ_mem := hσ
    φ := φ (modulus σ)
    φ' := φ' (modulus σ)
    continuousOn := continuousOn_φ hk
    continuousOn' := continuousOn_φ' hk
    hasDerivAt _ hq := hasDerivAt_φ hk (extendedHalfDisc_subset_domain hk (halfDisc_subset hq))
    im_real x _ := φ_ofReal_im hk x
    im_cut _ := im_φ_cut hσ
    re_circle _ := re_φ_eq_rate hk
    re_slit q hq re le := by
      rw [eq_mul_I re]
      exact re_φ_slit hσ ⟨hq.2.1, le⟩
    re_axis_le q hq re := by
      rw [eq_mul_I re]
      exact re_φ_axis_le hσ (height hq)
    le_J q hq norm := by
      rw [J_on_circle hk hq norm, ← J_one hk]
      exact (strictAntiOn_J hk).antitoneOn (sqrt_nonneg _) (zero_le_one' ℝ)
        (sqrt_le_one.2 (sub_le_self _ (by positivity)))
    S_le q hq re := by
      rw [eq_mul_I re]
      rcases le_total q.im σ with h | h
      · obtain ⟨x, hx, eq⟩ := exists_φ'_on_slit hσ ⟨hq.2.1, h⟩
        rw [eq, S_of_slit_value]
        exact hx.2
      · obtain ⟨y, -, eq⟩ := φ'_on_cut hσ ⟨h, (height hq).2⟩
        have := (S_pos hk hk.1).le.trans (S_self hk).le
        simpa [eq, sq] using this }⟩

/-- For `k = 1` the point `i` lies on both edges, where the two ceilings therefore agree (Lemma 7.2). -/
theorem rate_one : rate 1 = 1 / 2 := by
  have one : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have outer := re_φ_slit (s := 1) one ⟨zero_le_one, le_rfl⟩
  rw [show modulus 1 = 1 by norm_num [modulus], re_φ_eq_rate one (mul_I_mem_quarter ⟨zero_le_one, le_rfl⟩) (by simp),
    show ‖1 + (1 : ℝ) * Complex.I‖ = √2 by norm_num [Complex.norm_eq_sqrt_sq_add_sq], log_sqrt zero_le_two] at outer
  exact mul_right_cancel₀ (log_pos one_lt_two).ne' (by linarith)

end DelsarteLimit
