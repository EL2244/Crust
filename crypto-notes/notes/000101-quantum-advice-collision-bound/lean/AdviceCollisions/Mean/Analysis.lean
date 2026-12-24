import Mathlib

/-!
# Three facts about entire functions

Each is a theorem of Mathlib, put in the form in which we use it.
-/

namespace AdviceCollisions
open Asymptotics Filter Topology Metric
variable {F : ℂ → ℂ} {k : ℕ} {R C : ℝ}

/-- The difference quotient has a removable singularity. -/
theorem differentiable_dslope (entire : Differentiable ℂ F) (c : ℂ) : Differentiable ℂ (dslope F c) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 entire.differentiableOn)

/-- The maximum principle on a disk. -/
theorem norm_le_of_circle (entire : Differentiable ℂ F) (circle : ∀ z, ‖z‖ = R → ‖F z‖ ≤ C) {z : ℂ} (inside : ‖z‖ < R) :
    ‖F z‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball entire.diffContOnCl
    (fun w on => circle w (mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere on)))
    (subset_closure (mem_ball_zero_iff.2 inside))

/-- **Schwarz's lemma,** for a zero of order at least `k` at the origin. -/
theorem norm_at_one_le (entire : Differentiable ℂ F) (zero : F =O[𝓝 0] (· ^ k)) (one_lt : 1 < R)
    (circle : ∀ z, ‖z‖ = R → ‖F z‖ ≤ C) : ‖F 1‖ ≤ C / R ^ k := by
  cases k with
  | zero => simpa using norm_le_of_circle entire circle (z := 1) (by simpa using one_lt)
  | succ k =>
    have origin : F 0 = 0 := zero.eq_zero_imp.self_of_nhds (by simp)
    simpa [origin, div_eq_mul_inv] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (c := 0) (z := 1) (R₁ := R)
      (R₂ := C) (n := k) entire.differentiableOn
      (fun z inside => by simpa [origin] using norm_le_of_circle entire circle (mem_ball_zero_iff.1 inside))
      (by simpa [origin] using (zero.trans_isLittleO (isLittleO_pow_pow k.lt_succ_self)).norm_right) (by simpa using one_lt)

end AdviceCollisions
