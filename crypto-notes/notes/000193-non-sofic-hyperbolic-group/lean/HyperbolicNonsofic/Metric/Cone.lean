import HyperbolicNonsofic.Metric.Angle
import HyperbolicNonsofic.Metric.Gluing
import HyperbolicNonsofic.Metric.Polar
import HyperbolicNonsofic.Metric.Stewart

/-!
# The cone over a link

The cone has an infinite hyperbolic sector of angle `α` for each edge of the link. It satisfies Stewart's inequality,
which is Berestovskii's theorem [BH, II.3.14] for graphs. To see this, take a triangle `xyz` and a point `m` on `yz`,
and map the cone to the plane by wrapping the link from the direction of `m`. The map keeps the length of `yz` and all
distances from `m`, and increases no other distance.
-/

noncomputable section

namespace HyperbolicNonsofic.Link

open Real Hyperboloid

variable {V : Type} {L : Link V}

/-- A point of the cone has a distance `r` from the tip and a direction. -/
structure Cone (L : Link V) where
  r : ℝ
  r_nonneg : 0 ≤ r
  dir : L.Point

namespace Cone

variable {x y : L.Cone} {c : L.Point} {ρ : L.Point → ℝ}

/-- The map to the plane that sends the direction `w` to the direction `ρ w`. -/
def wrap (ρ : L.Point → ℝ) (x : L.Cone) : Hyperboloid := polar x.r (ρ x.dir)

/-- Distances are given by the law of cosines. -/
instance : Dist L.Cone := ⟨fun x y => dist (polar x.r 0) (polar y.r (angle x.dir y.dir))⟩

theorem dist_def (x y : L.Cone) : dist x y = dist (polar x.r 0) (polar y.r (angle x.dir y.dir)) := rfl

theorem dist_wrap_le (h : IsWrapping c ρ) (x y : L.Cone) : dist (wrap ρ x) (wrap ρ y) ≤ dist x y :=
  dist_polar_le x.r_nonneg y.r_nonneg (by simpa using h.shrinks x.dir y.dir)

theorem dist_wrap (h : IsWrapping y.dir ρ) (x : L.Cone) : dist (wrap ρ x) (wrap ρ y) = dist x y := by
  simp [dist_def, wrap, dist_polar, h.keeps]

/-- The different descriptions of a point are at distance zero. -/
instance : PseudoMetricSpace L.Cone where
  dist_self x := by simp [dist_def]
  dist_comm x y := by simp only [dist_def, dist_polar, angle_comm x.dir, mul_comm]
  dist_triangle x y z := by
    have h := isWrapping_angle z.dir
    rw [← dist_wrap h]
    exact (dist_triangle ..).trans (add_le_add (dist_wrap_le h x y) (dist_wrap_le h y z))

/-- **The cone is CAT(−1).** -/
theorem hasStewartPoints (L : Link V) : HasStewartPoints L.Cone := by
  intro y z a b ha hb sum
  -- Divide the segment in the plane.
  obtain ⟨Q, hx, hy, hQ⟩ := exists_combination ha hb (sum.trans (dist_def y z))
  have pos := sinh_pos_iff.2 (add_pos ha hb)
  obtain ⟨r, hr, t, ⟨h₀, h₁⟩, rfl, ends⟩ := exists_polar_in_sector (P := Q)
    (div_nonneg (mul_nonneg (sinh_nonneg_iff.2 y.r_nonneg) (sinh_pos_iff.2 hb).le) pos.le)
    (div_nonneg (mul_nonneg (sinh_nonneg_iff.2 z.r_nonneg) (sinh_pos_iff.2 ha).le) pos.le)
    (angle_nonneg y.dir z.dir) (angle_le_pi _ _) (by simp only [hx, polar, cos_zero]; ring)
    (by simp only [hy, polar, sin_zero]; ring)
  -- Find the same point in the cone, and compare.
  obtain ⟨c, ρ, wrapping, ρy, ρc, ρz⟩ := exists_isWrapping h₀ h₁ ends
  refine ⟨⟨r, hr, c⟩, fun x => ?_⟩
  have shrinks (w) := (cosh_le_cosh_iff dist_nonneg dist_nonneg).2 (dist_wrap_le wrapping x w)
  calc _ = cosh (dist (wrap ρ x) (wrap ρ y)) * sinh b + cosh (dist (wrap ρ x) (wrap ρ z)) * sinh a := by
        rw [← dist_wrap (y := ⟨r, hr, c⟩) wrapping]
        simp only [cosh_dist, wrap, ρy, ρc, ρz, hQ]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (shrinks y) (sinh_pos_iff.2 hb).le)
        (mul_le_mul_of_nonneg_right (shrinks z) (sinh_pos_iff.2 ha).le)

/-- Folding lays all the sectors on top of each other. -/
abbrev fold : L.Cone → Hyperboloid := wrap Point.θ

/-- The two points lie in a common sector. The tip lies in all of them. -/
def SameSector (x y : L.Cone) : Prop := SameEdge x.dir y.dir ∨ x.r = 0 ∨ y.r = 0

theorem SameSector.dist_le (h : SameSector x y) : dist x y ≤ dist x.fold y.fold := by
  obtain near | tip | tip := h
  · refine dist_polar_le x.r_nonneg y.r_nonneg ?_
    rw [zero_sub, cos_neg]
    have := x.dir.θ_mem
    have := y.dir.θ_mem
    exact cos_le_cos_angle near.path.angle_le (abs_le.2 ⟨by linarith [L.α_lt], by linarith [L.α_lt]⟩)
  all_goals simp [dist_def, wrap, dist_polar, tip]

/-- The cone is glued from its sectors. A segment passes either through the tip or through a fan of sectors. -/
theorem isGlued (L : Link V) : IsGlued SameSector (fold (L := L)) where
  refl _ := .inl (.inl ⟨rfl, rfl⟩)
  symm := Or.imp SameEdge.symm Or.symm
  short {F} hF x y := by
    obtain far | close := (angle_le_pi x.dir y.dir).eq_or_lt
    · have h₁ := hF x ⟨0, le_rfl, x.dir⟩ (.inr (.inr rfl))
      have h₂ := hF ⟨0, le_rfl, x.dir⟩ y (.inr (.inl rfl))
      have : dist x y = x.r + y.r := cosh_injOn dist_nonneg (add_nonneg x.r_nonneg y.r_nonneg)
        (by simp [dist_def, cosh_dist, form_polar, far, cosh_add])
      rw [dist_comm] at h₁
      simp only [fold, wrap, dist_origin x.r_nonneg, dist_origin y.r_nonneg] at h₁ h₂
      linarith
    refine angle_induction (motive := fun w => ∀ r hr, F ⟨r, hr, w⟩ - F x ≤ dist x ⟨r, hr, w⟩) close
      (fun r hr => ?_) (fun w w' near sum ih r hr => ?_) y.r y.r_nonneg
    · simpa [dist_def, wrap, dist_polar] using hF x ⟨r, hr, x.dir⟩ (.inl (.inl ⟨rfl, rfl⟩))
    obtain ⟨s, hs, between⟩ := exists_between_polar x.r_nonneg hr (angle_nonneg x.dir w)
      (by rw [sum]; simp) (angle_le_pi x.dir w')
    have last : F ⟨r, hr, w'⟩ - F ⟨s, hs, w⟩ ≤ dist (polar s (angle x.dir w)) (polar r (angle x.dir w')) := by
      simpa [wrap, dist_polar, sum] using hF ⟨s, hs, w⟩ ⟨r, hr, w'⟩ (.inl near)
    have := ih s hs
    simp only [dist_def, Between] at this between ⊢
    linarith

end Cone

end HyperbolicNonsofic.Link
