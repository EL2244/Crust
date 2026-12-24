import DelsarteLimit.Contours.Edges

/-! # A contour may go round the outside of a corner

An admissible function continues a little beyond each corner, so a path need not start inside the quarter disc. This is
used for the bulk terms in the proof of Proposition 11.1. -/

open Set Metric Real

namespace DelsarteLimit

/-- The flux can be computed along a segment from any real point near the corner to the edge, and then along the
edge. -/
theorem Admissible.abs_flux_le_of_detour {σ ρ y φ K : ℝ} {f : ℂ → ℂ} (hf : Admissible σ ρ f) (hσ : σ ∈ Ioc 0 1)
    (hρ : ρ ∈ Ioc 0 1) (e : Edge) (hφ : φ ∈ Icc 0 (e.maxFreq σ))
    (segment : ∀ t ∈ Icc (0 : ℝ) 1, y + t * (e.path φ - y) ∈ ball (e.corner : ℂ) ρ ∧ ‖f (y + t * (e.path φ - y))‖ ≤ K)
    (edge : ∀ θ ∈ Icc φ (e.maxFreq σ), ‖f (e.path θ)‖ ≤ K) : |flux σ f| ≤ 4 * K := by
  have hy : (y : ℂ) ∈ ball (e.corner : ℂ) ρ := by simpa using (segment 0 (by simp)).1
  have hp : e.path φ ∈ ball (e.corner : ℂ) ρ := by simpa using (segment 1 (by simp)).1
  have holomorphic := hf.differentiableOn.mono e.ball_corner_subset
  have convex := convex_ball (e.corner : ℂ) ρ
  have integrand := hf.integrand hρ.1
  -- The step along the real axis, from the corner to `y`, contributes nothing.
  have path : flux σ f = (segmentIntegral f y (e.path φ)).im + fluxFrom σ f (e.path φ) := by
    have corner := ofReal_mem_region e.corner_mem e.corner_mem
    rw [hf.flux_eq hρ.1 hσ e.corner_mem, integrand.fluxFrom_eq_add hσ corner (mem_region_unit (e.path_mem_quarter hφ)),
      ← holomorphic.segmentIntegral_add convex (mem_ball_self hρ.1) hy hp, Complex.add_im,
      im_segmentIntegral_ofReal convex (fun s hs => hf.im_eq_zero s (e.ball_corner_subset hs)) (mem_ball_self hρ.1) hy,
      zero_add]
  have length : ‖e.path φ - y‖ ≤ 2 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (e.path φ) y e.corner, mem_ball.1 hy, mem_ball.1 hp, hρ.2]
  have first := (Complex.abs_im_le_norm _).trans (segmentIntegral.norm_le fun t ht => (segment t ht).2)
  have rest := integrand.abs_fluxFrom_path_le e hσ e.corner_mem hφ edge
  rw [path]
  refine (abs_add_le _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_left length ((norm_nonneg _).trans (edge φ ⟨le_rfl, hφ.2⟩))]

end DelsarteLimit
