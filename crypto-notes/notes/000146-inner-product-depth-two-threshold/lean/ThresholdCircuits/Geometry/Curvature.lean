import ThresholdCircuits.Geometry.Geodesics
import ThresholdCircuits.Geometry.Strip

/-!
# Obstructions have nonpositive curvature

Let `m` lie between `x` and `y`. Fill in the triangles `x m z` and `y m z` by cones, and take a short cut through each,
to a point `m'` near `m` on the way to `z`. The two short cuts together are at least as long as `xy`. To first order,
this is the CN inequality of Bruhat and Tits.
-/

namespace ThresholdCircuits.System.IsObstruction

open Filter Topology Real Geometry

variable {V : Type} {S : System} {ρ : V → V → ℝ}

/-- There is a point `m'`, in an extension, whose distance `d x` from each `x` is at most what it would be in the
plane. -/
theorem exists_shortcut (h : S.IsObstruction ρ) (m z : V) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ d : V → ℝ, (∀ x y, ρ x y ≤ d x + d y) ∧
    ∀ x, d x ^ 2 ≤ ρ x m ^ 2 * (1 - θ + 5 * θ ^ 2) + θ * (ρ z x ^ 2 - (exp (-θ) * ρ z m) ^ 2) := by
  obtain ⟨V₁, ρ₁, ι₁, γ₁, h₁, geo₁⟩ := h.exists_geodesics
  obtain ⟨V₂, ρ₂, ι₂, γ₂, h₂, geo₂⟩ := h₁.exists_geodesics
  let clamp : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  refine ⟨fun x => ρ₂ (ι₂ (ι₁ x)) (γ₂ (ι₁ z) (ι₁ m) (exp (-θ))), fun x y => ?_, fun x => ?_⟩
  · rw [← geo₁.old, ← geo₂.old]
    exact (h₂.metric.triangle _ _ _).trans_eq (congrArg _ (h₂.metric.symm _ _))
  have cone : IsCone ρ₂ (ι₂ (ι₁ z)) (fun t => γ₂ (ι₁ z) (γ₁ x m (clamp t)))
      (fun t => ρ₁ (ι₁ z) (γ₁ x m (clamp t))) (ρ x m) := by
    refine ⟨fun t => geo₂.left _ _, fun t => geo₂.along _ _, fun t t' r hr => ?_, ρ z x + ρ x m, fun t => ?_⟩
    · refine (geo₂.cone _ _ _ r hr).trans (mul_le_mul_of_nonneg_left ?_ hr.1)
      rw [geo₁.along _ _ _ (clamp t).2 _ (clamp t').2]
      exact mul_le_mul_of_nonneg_right (Set.abs_projIcc_sub_projIcc _) (h.metric.nonneg x m)
    · linarith [h₁.metric.triangle (ι₁ z) (ι₁ x) (γ₁ x m (clamp t)), geo₁.old z x, geo₁.left x m _ (clamp t).2,
        mul_le_of_le_one_left (h.metric.nonneg x m) (clamp t).2.2]
  have first : ρ₁ (ι₁ x) (γ₁ x m 0) = 0 := by simp [geo₁.left]
  have last : ρ₁ (γ₁ x m 1) (ι₁ m) = 0 := by simp [geo₁.right]
  have start : ρ₂ (γ₂ (ι₁ z) (γ₁ x m 0) 1) (ι₂ (γ₁ x m 0)) = 0 := by simp [geo₂.right]
  have finish : ρ₂ (γ₂ (ι₁ z) (γ₁ x m 1) (exp (-θ))) (γ₂ (ι₁ z) (ι₁ m) (exp (-θ))) = 0 :=
    ((geo₂.cone _ _ _ _ ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩).trans_eq (by rw [last, mul_zero])).antisymm
      (h₂.metric.nonneg _ _)
  have := cone.shortcut h₂.eightPoint (h.metric.nonneg x m) θ0 (ι₂ (ι₁ x))
  simp only [clamp, Set.projIcc_left, Set.projIcc_right] at this
  rwa [h₂.metric.congr finish, h₂.metric.congr start, geo₂.old, first, sub_zero, ← h₁.metric.congr first,
    h₁.metric.congr last, geo₁.old, geo₁.old] at this

/-- Stewart's formula for a point `m` between `x` and `y` holds as an inequality. -/
theorem stewart (h : S.IsObstruction ρ) {x m y : V} (between : ρ x m + ρ m y ≤ ρ x y) (z : V) :
    (ρ x m + ρ m y) * (ρ z m ^ 2 + ρ x m * ρ m y) ≤ ρ m y * ρ z x ^ 2 + ρ x m * ρ z y ^ 2 := by
  have a0 := h.metric.nonneg x m
  have b0 := h.metric.nonneg m y
  have nearly (θ : ℝ) (θ0 : 0 < θ) : (ρ x m + ρ m y) * ((exp (-θ) * ρ z m) ^ 2 + ρ x m * ρ m y * (1 - 5 * θ)) ≤
      ρ m y * ρ z x ^ 2 + ρ x m * ρ z y ^ 2 := by
    obtain ⟨d, triangle, le⟩ := h.exists_shortcut m z θ0
    have ley := le y
    rw [h.metric.symm y m] at ley
    refine le_of_mul_le_mul_left ?_ θ0
    linarith [mul_le_mul_of_nonneg_left (le x) b0, mul_le_mul_of_nonneg_left ley a0,
      mul_le_mul_of_nonneg_left (between.trans (triangle x y)) (mul_nonneg a0 b0),
      mul_nonneg b0 (sq_nonneg (d x - ρ x m)), mul_nonneg a0 (sq_nonneg (d y - ρ m y))]
  have continuous : Continuous fun θ => (ρ x m + ρ m y) * ((exp (-θ) * ρ z m) ^ 2 + ρ x m * ρ m y * (1 - 5 * θ)) := by
    fun_prop
  simpa using le_of_tendsto (x := 𝓝[>] 0) continuous.continuousWithinAt (eventually_nhdsWithin_of_forall nearly)

/-- **The CN inequality.** A point that divides `xy` in the ratio `t` is no farther from `z` than it would be in the
plane. -/
theorem curvature (h : S.IsObstruction ρ) {x m y : V} {t : ℝ} (left : ρ x m = t * ρ x y)
    (right : ρ m y = (1 - t) * ρ x y) (z : V) :
    ρ z m ^ 2 ≤ (1 - t) * ρ z x ^ 2 + t * ρ z y ^ 2 - t * (1 - t) * ρ x y ^ 2 := by
  rcases (h.metric.nonneg x y).eq_or_lt with zero | pos
  · rw [← h.metric.congr (left.trans (by rw [← zero, mul_zero])), ← h.metric.congr zero.symm z, ← zero]
    linarith
  have := h.stewart (x := x) (m := m) (y := y) (by linarith) z
  rw [left, right] at this
  exact le_of_mul_le_mul_left (by linarith) pos

end ThresholdCircuits.System.IsObstruction
