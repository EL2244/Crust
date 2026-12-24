import DelsarteLimit.Contours.Deep
import DelsarteLimit.Contours.Descent

/-! # Every term has a contour (Lemma 10.2)

The contour of a bulk term is its edge. The contour of a light term descends from its saddle and then follows a
valley. The statements do not name the contours. They say that the flux is bounded by the values of the integrand on a
set that holds one. -/

open Set Metric Real Filter

namespace DelsarteLimit.Sheet

variable (U : Sheet) (e : Edge)

/-- The flux can be computed along either edge. -/
theorem flux_le_of_edge : ∃ L > 0, ∀ ρ > 0, ∀ f K, Admissible U.σ ρ f →
    (∀ θ ∈ Icc 0 (e.maxFreq U.σ), ‖f (e.path θ)‖ ≤ K) → |flux U.σ f| ≤ L * K := by
  refine ⟨2, zero_lt_two, fun ρ hρ f K hf bound => ?_⟩
  rw [hf.flux_eq hρ U.σ_mem e.corner_mem]
  exact (hf.integrand hρ).abs_fluxFrom_corner_le e U.σ_mem e.corner_mem bound

/-- A light term has a contour on which it is highest at its saddle, and is lower by a fixed amount away from the
saddle. -/
theorem flux_le_of_light {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, ∃ L > 0, ∀ x ∈ Icc 0 (U.dist e), ∀ ρ > 0, ∀ f K, Admissible U.σ ρ f →
      (∀ q ∈ quarter, U.height e x q ≤ U.level e x → ‖q - U.saddle e x‖ < r → ‖f q‖ ≤ K) →
      (∀ q ∈ quarter, U.height e x q ≤ U.level e x - d → ‖f q‖ ≤ K) → |flux U.σ f| ≤ L * K := by
  obtain ⟨d, hd, descent⟩ := U.exists_descent e hr
  obtain ⟨L, hL, valley⟩ := U.fluxFrom_le_of_deep e hd
  refine ⟨d / 2, half_pos hd, r + L, add_pos hr hL, fun x hx ρ hρ f K hf near deep => ?_⟩
  obtain ⟨p, hp, close, low, falls⟩ := descent x hx
  have hs := U.saddle_mem e hx
  have step := (hf.integrand hρ).abs_fluxFrom_le U.σ_mem (ofReal_mem_region hs hs) (mem_region_unit hp) fun t ht =>
    near _ (segment_mem_quarter (ofReal_mem_quarter hs) hp ht) (falls t ht) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt close)
  rw [hf.flux_eq hρ U.σ_mem hs]
  linarith [valley x hx p hp low _ _ f K (hf.integrand hρ) deep,
    mul_le_mul_of_nonneg_left close.le ((norm_nonneg _).trans (deep p hp (by linarith)))]

variable {U e} in
theorem Dominated.const_nonneg {x K : ℝ} {N : ℕ} {f : ℂ → ℂ} (h : U.Dominated e x N K f) : 0 ≤ K :=
  (mul_nonneg_iff_of_pos_right (exp_pos _)).1 ((norm_nonneg _).trans (h _ (ofReal_mem_quarter e.corner_mem)))

variable {U e} in
theorem Dominated.norm_le_of_height_le {x K ε : ℝ} {N : ℕ} {f : ℂ → ℂ} {q : ℂ} (h : U.Dominated e x N K f)
    (hq : q ∈ quarter) (low : U.height e x q ≤ U.level e x + ε) : ‖f q‖ ≤ K * exp (ε * N) :=
  (h q hq).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [N.cast_nonneg (α := ℝ)])) h.const_nonneg)

/-- A term within `K` times its allowance has flux `O(K)`. -/
theorem flux_le : ∃ L > 0, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ ρ > 0, ∀ N K f, Admissible U.σ ρ f → U.Dominated e x N K f →
    |flux U.σ f| ≤ L * K := by
  obtain ⟨L₁, h₁, bulk⟩ := U.flux_le_of_edge e
  obtain ⟨d, hd, L₂, h₂, light⟩ := U.flux_le_of_light e zero_lt_one
  refine ⟨L₁ + L₂, add_pos h₁ h₂, fun x hx ρ hρ N K f hf dom => ?_⟩
  have bound {q} (hq : q ∈ quarter) (low : U.height e x q ≤ U.level e x) : ‖f q‖ ≤ K := by
    simpa using dom.norm_le_of_height_le (ε := 0) hq (by linarith)
  rcases le_total x (U.dist e) with h | h
  · refine (light x ⟨hx.1, h⟩ ρ hρ f K hf (fun q hq low _ => bound hq low) fun q hq low => bound hq ?_).trans ?_
    · linarith
    · exact mul_le_mul_of_nonneg_right (by linarith) dom.const_nonneg
  · refine (bulk ρ hρ f K hf fun θ hθ => bound (e.path_mem_quarter hθ) (U.height_path_le_level e ⟨h, hx.2⟩ hθ)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) dom.const_nonneg

end DelsarteLimit.Sheet
