import OTThreshold.Headline.BestEstimate

/-! # The error of a nearly best estimate looks like noise (Step 4 of Theorem 12.1)

If the error were correlated with anything that can be computed from the view, then a small step in that direction would give
a noticeably better estimate. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography Filter

variable {V Z Z' ι : Type} [Coded V] [Coded Z] [Coded Z'] {I J : Set ℕ} {δ ε : ℝ} {ρ : ℕ → Law (V × F2)}

/-- The algorithm `F` computes `z` from the view, and `value z` estimates the sign. The error is uncorrelated, up to `δ`,
with all that can be computed from the view and `z`. -/
def Calibrated (J : Set ℕ) (δ : ℝ) (ρ : ℕ → Law (V × F2)) (F : ℕ → V → Law Z) (value : Z → Estimate) : Prop :=
  ∀ T : Predictor (V × Z), ∀ᶠ κ in along J,
    |(ρ κ).ex fun p => (F κ p.1).ex fun z => (bitSign p.2 - (value z).val) * T.mean κ (p.1, z)| ≤ δ

namespace Dichotomy

/-- The estimate `f`, moved by `s` times the value of `T`. -/
def nudge (f : Predictor V) (s : ℚ) (T : Predictor (V × Estimate)) : Predictor V :=
  ⟨fun κ v => (f.run κ v).bind fun t => (T.run κ (v, t)).map fun u => .clip (t.val + s * u.val), by efficient⟩

theorem error_nudge_le (f : Predictor V) (s : ℚ) (T : Predictor (V × Estimate)) (κ : ℕ) (ρ : Law (V × F2)) :
    (nudge f s T).error κ ρ ≤ f.error κ ρ + s ^ 2 -
      2 * s * ρ.ex fun p => (f.run κ p.1).ex fun t => (bitSign p.2 - t.val) * T.mean κ (p.1, t) := by
  have step (y : F2) (t u : Estimate) : (bitSign y - (Estimate.clip (t.val + s * u.val)).val) ^ 2 ≤
      (bitSign y - t.val) ^ 2 + s ^ 2 - 2 * s * ((bitSign y - t.val) * u.val) := by
    have clipped := sq_le_sq.2 (Estimate.abs_sub_clip_le (abs_bitSign y).le (t.val + s * u.val))
    push_cast at clipped
    linarith [mul_le_of_le_one_right (sq_nonneg (s : ℝ)) ((sq_le_one_iff_abs_le_one _).2 u.abs_cast_le)]
  refine (ρ.ex_mono fun p => (f.run κ p.1).ex_mono fun t => (T.run κ (p.1, t)).ex_mono (step p.2 t)).trans_eq ?_
  simp only [Predictor.error, Predictor.ex, Predictor.mean, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul]

end Dichotomy

open Dichotomy in
theorem NearlyBest.calibrated {f : Predictor V} {s : ℚ} (best : NearlyBest J δ ρ f) (square : δ = s ^ 2)
    (pos : (0 : ℝ) < s) : Calibrated J s ρ f.run fun t => t := fun T => by
  filter_upwards [best (nudge f s T), best (nudge f (-s) T)] with κ up down
  have up' := error_nudge_le f s T κ (ρ κ)
  have down' := error_nudge_le f (-s) T κ (ρ κ)
  rw [Rat.cast_neg] at down'
  exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) pos, le_of_mul_le_mul_left (by linarith) pos⟩

namespace Calibrated
variable {F : ℕ → V → Law Z} {value value' : Z → Estimate}

theorem subset (h : Calibrated I δ ρ F value) (sub : J ⊆ I) : Calibrated J δ ρ F value :=
  fun T => (h T).filter_mono (along_mono sub)

/-- The estimates may be moved a little. -/
theorem perturb (h : Calibrated J δ ρ F value) (near : ∀ z, |((value z).val - (value' z).val : ℝ)| ≤ ε - δ) :
    Calibrated J ε ρ F value' := fun T => (h T).mono fun κ small => by
  have moved (p : V × F2) (z : Z) : |(bitSign p.2 - (value' z).val) * T.mean κ (p.1, z) -
      (bitSign p.2 - (value z).val) * T.mean κ (p.1, z)| ≤ ε - δ := by
    rw [← sub_mul, sub_sub_sub_cancel_left, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (T.abs_mean_le _ _)).trans (near z)
  have close := (ρ κ).abs_ex_sub_le_const fun p => (F κ p.1).abs_ex_sub_le_const (moved p)
  rw [abs_le] at small close ⊢
  constructor <;> linarith [small.1, small.2, close.1, close.2]

/-- Whatever in `z` the estimate does not depend on may be forgotten. -/
theorem map (h : Calibrated J δ ρ F value) {r : Z → Z'} (hr : PolyTime r) {value' : Z' → Estimate}
    (same : ∀ z, value' (r z) = value z) : Calibrated J δ ρ (fun κ v => (F κ v).map r) value' := fun T => by
  simp only [Law.ex_map, same]
  exact h ⟨fun κ p => T.run κ (p.1, r p.2), ppt_iff.2 (T.psample_run (by ptime) (.pair (by ptime) (hr.call (by ptime))))⟩

/-- Other values may be computed from the view alongside, since the test could have computed them itself. -/
theorem pi [Coded ι] [Finite ι] {F : ι → ℕ → V → Law Z} (ppt : PPT fun κ v => Law.pi fun i => F i κ v) (i : ι)
    (h : Calibrated J δ ρ (F i) value) :
    Calibrated J δ ρ (fun κ v => Law.pi fun i => F i κ v) fun z => value (z i) := fun T => by
  classical
  let T' : Predictor (V × Z) :=
    ⟨fun κ p => (Law.pi fun i => F i κ p.1).bind fun z => T.run κ (p.1, Function.update z i p.2), by efficient [ppt.call]⟩
  refine (h T').mono fun κ => le_of_eq_of_le (congrArg _ ((ρ κ).ex_congr fun p => ?_))
  rw [Law.ex_pi_update _ i, Law.ex_comm]
  simp only [Function.update_self, Law.ex_const_mul]
  rfl

end Calibrated
end OTThreshold
