import Mathlib

/-!
# The angle `arcsin √p` of a probability
-/

noncomputable section
namespace AddingPhases.LowerBound
open Real

theorem hasDerivAt_arcsin_sqrt {p : ℝ → ℝ} {p' θ : ℝ} (h : HasDerivAt p p' θ) (pos : 0 < p θ) (lt : p θ < 1) :
    HasDerivAt (fun θ => arcsin √(p θ)) (p' / (√(p θ) * √(1 - p θ)) / 2) θ := by
  have outer := hasDerivAt_arcsin (x := √(p θ)) (by linarith [sqrt_nonneg (p θ)]) (by simpa using lt.ne)
  refine (outer.comp θ (h.sqrt pos.ne')).congr_deriv ?_
  rw [sq_sqrt pos.le]; ring

theorem arcsin_sqrt_le {p : ℝ} (h : p ≤ 1 / 8) : arcsin √p ≤ 0.3617 := by
  rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
  refine le_trans (sqrt_le_iff.2 ⟨by norm_num, h.trans (by norm_num)⟩) (sin_gt_sub_cube (by norm_num)).le

theorem le_arcsin_sqrt {p : ℝ} (h : 0.4999 ≤ p) : 0.785 ≤ arcsin √p := by
  rw [le_arcsin_iff_sin_le' ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
  refine le_sqrt_of_sq_le ?_
  have rest : sin 0.0007 ≤ sin (π / 2 - 2 * 0.785) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith) (by linarith [pi_gt_d4])
  rw [sin_pi_div_two_sub] at rest
  rw [sin_sq_eq_half_sub]
  linarith [sin_gt_sub_cube (x := 0.0007) (by norm_num)]

end AddingPhases.LowerBound
