import FourSphere.Sliding.GeneralPosition
import FourSphere.Sliding.Squeezing

/-!
# One curve can slide past another

This is where four dimensions differ from three. Suppose that a slide `k` moves a curve `X`, which misses a second curve
`Y` before and after. Then a homeomorphism that leaves `Y` alone does the same as `k` on a neighbourhood of `X`.

If `k` is supported in one ball, we pull its support off `Y` without touching `X`. In general we first move `Y` off the
intermediate positions of `X`.
-/
namespace FourSphere.Sliding

open Set Metric Equiv

variable {C U V X Y : Set (R 4)} {k p α : Perm (R 4)}

/-- The sets `X` and `Y` do not meet inside `U`. -/
def Apart (U X Y : Set (R 4)) : Prop := ∀ x ∈ U, x ∈ X → x ∉ Y

/-- A compact part of a ball can be pulled off the curve `Y` without touching the curve `X`. We start from a point off
`Y` and grow it by sweeps. Before each sweep, general position takes the shadow of `Y` off `X`. -/
theorem exists_evacuation {c : R 4} {r : ℝ} (hX : IsCurve X) (hY : IsCurve Y) (apart : Apart (ball c r) X Y)
    (hC : IsCompact C) (sub : C ⊆ ball c r) : ∃ σ, IsMove (ball c r \ X) σ ∧ ∀ x ∈ C, σ x ∉ Y := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨1, .one, nofun⟩
  obtain ⟨δ, pos, margin⟩ := hC.exists_forall_le' (a := 0) (f := fun x => r - dist x c) (by fun_prop)
    fun x hx => sub_pos.2 (sub hx)
  obtain ⟨w, -, short, off⟩ := exists_generic (X := {c}) ⟨isCompact_singleton, {(c, 0)}, by simp⟩ hY 0
    (show 0 < δ / 3 by linarith)
  have near : dist (c + w) c < δ / 3 := by rwa [dist_eq_norm, add_sub_cancel_left]
  obtain ⟨s, large, small⟩ := exists_rat_btwn (show r - 2 * δ / 3 < r - δ / 3 by linarith)
  have inner : C ⊆ closedBall (c + w) (0 + s) := fun x hx =>
    mem_closedBall.2 (by linarith [margin x hx, dist_triangle_right x (c + w) c])
  have outer : closedBall (c + w) (0 + s) ⊆ ball c r := fun x hx =>
    mem_ball.2 (by linarith [mem_closedBall.1 hx, dist_triangle x (c + w) c])
  refine (cube_induction (P := fun Q => ∃ σ, IsMove (ball c r \ X) σ ∧ ∀ x ∈ Q, σ x ∉ Y) le_rfl
    (by linarith [margin z hz, dist_nonneg (x := z) (y := c)]) ⟨1, .one, fun x hx => ?_⟩ ?_).imp
    fun σ h => ⟨h.1, fun x hx => h.2 x (inner hx)⟩
  · simpa [dist_le_zero.1 hx] using off c rfl 0
  rintro Q v compact convex hv - inside ⟨σ, hσ, off⟩
  have swept := isCompact_sweep (v := v) compact
  obtain ⟨p, hp, generic⟩ := exists_slide_off (B := sweep Q v ∩ sweep X (-v)) (O := (ball c r \ X) \ Q) (u := v)
    (hY.move hσ.inv) (swept.inter_right (isCompact_sweep hX.compact).isClosed) hX
    (by rintro _ ⟨-, x, hx, t, -, rfl⟩; exact ⟨t, by simpa using hx⟩)
    ((isOpen_ball.sdiff hX.compact.isClosed).sdiff compact.isClosed) (by
      rintro _ ⟨⟨y, hy, rfl⟩, mem, -⟩
      have : y ∈ ball c r := (hσ.inv.mono fun _ h => h.1).mem_iff.1 (outer (inside mem))
      exact ⟨hσ.inv.mem_iff.2 ⟨this, (apart y this · hy)⟩, fun h => off _ h (by simpa using hy)⟩)
  obtain ⟨l, hl, pulled⟩ := exists_slide_sweep (O := ball c r \ X) compact convex hv
    ((hY.move hσ.inv).move hp.isMove).compact.isClosed
    (by
      rintro _ hx ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hp.isMove.eq_of_apply_notMem fun h => h.2 hx] at hx
      exact off _ hx (by simpa using hy))
    (isOpen_ball.sdiff hX.compact.isClosed) (by
      rintro _ ⟨hx, _, ⟨mem, y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨outer (inside hx), fun h => generic y hy ⟨mem, _, h, t, ht, by simp⟩⟩)
  exact ⟨σ * p⁻¹ * l, (hσ.mul (hp.isMove.inv.mono fun _ h => h.1)).mul hl.isMove,
    fun x hx hit => pulled x hx ⟨_, ⟨_, hit, rfl⟩, by simp⟩⟩

/-- A homeomorphism of `U` that is the identity near `Y` agrees with `k` near `X`. -/
def Avoids (U X Y : Set (R 4)) (k : Perm (R 4)) : Prop := ∃ α, IsMove (U \ Y) α ∧ IsMove (U \ X) (α⁻¹ * k)

/-- If `α` agrees with `k` near `X`, it suffices to pull the support of `α` off `Y`, away from both positions of `X`. -/
theorem avoids_of_conj (hk : IsMove U k) (hα : IsMove V α) (agree : IsMove (U \ X) (α⁻¹ * k))
    (hp : IsMove (U \ (X ∪ k '' X)) p) (maps : MapsTo p V (U \ Y)) : Avoids U X Y k := by
  refine ⟨_, hα.conj hp.univ maps, ?_⟩
  have before : IsMove (U \ X) p := hp.mono fun _ h => ⟨h.1, fun mem => h.2 (.inl mem)⟩
  have after : IsMove (U \ X) (k⁻¹ * p⁻¹ * k⁻¹⁻¹) :=
    hp.inv.conj hk.univ.inv fun x h => ⟨hk.inv.mem_iff.2 h.1, fun mem => h.2 (.inr ⟨_, mem, by simp⟩)⟩
  simpa [mul_assoc] using (before.mul agree).mul after

/-- **A slide of one curve can avoid another.** -/
theorem IsSlide.avoids (hk : IsSlide U k) (hU : IsOpen U) (hX : IsCurve X) (hY : IsCurve Y) (before : Apart U X Y)
    (after : Apart U (k '' X) Y) : Avoids U X Y k := by
  induction hk generalizing X Y with
  | one => exact ⟨1, .one, .one⟩
  | @ball g k c r hg hk maps =>
    have move := hk.conj hg maps
    obtain ⟨C, compact, sub, hC⟩ := hk.exists_compact
    obtain ⟨σ, hσ, off⟩ := exists_evacuation ((hX.union (hX.move move)).move hg.inv) (hY.move hg.inv) (by
      rintro _ mem ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      obtain rfl := (g⁻¹).injective e
      have : y ∈ U := by simpa using maps mem
      exact hx.elim (before y this) (after y this) hy) compact sub
    refine avoids_of_conj move (hC.conj hg (mapsTo_image g C)) (by rw [inv_mul_cancel]; exact .one)
      (hσ.conj hg fun x h => ⟨maps h.1, fun mem => h.2 ⟨_, mem, by simp⟩⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [show (g * σ * g⁻¹) (g x) = g (σ x) by simp]
    exact ⟨maps ((hσ.mono fun _ h => h.1).mem_iff.2 (sub hx)), fun hit => off x hx ⟨_, hit, by simp⟩⟩
  | @mul k₂ k₁ hk₂ hk₁ ih₂ ih₁ =>
    have move := (hk₂.mul hk₁).isMove
    have middle := hX.move hk₁.isMove
    obtain ⟨C, compact, sub, hC⟩ := hk₁.isMove.exists_compact
    obtain ⟨p, hp, off⟩ := exists_slide_off (B := C ∩ k₁ '' X) (u := 0) hY (compact.inter_right middle.compact.isClosed)
      middle (fun x hx => ⟨0, by rw [zero_smul, add_zero]; exact hx.2⟩)
      (hU.sdiff (hX.union (hX.move move)).compact.isClosed)
      fun x hx => ⟨sub hx.2.1, fun h => h.elim (before x (sub hx.2.1)) (after x (sub hx.2.1)) hx.1⟩
    have ends : Apart U (X ∪ (k₂ * k₁) '' X) (p '' Y) := by
      rintro _ mem hx ⟨y, hy, rfl⟩
      rw [hp.isMove.eq_of_apply_notMem fun h => h.2 hx] at mem hx
      exact hx.elim (before y mem) (after y mem) hy
    have between : Apart U (k₁ '' X) (p '' Y) := by
      rintro _ mem ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have fixed := hC.eq_of_apply_notMem (x := x) fun h => off y hy (e ▸ ⟨h, x, hx, rfl⟩)
      exact ends _ mem (.inl (fixed.symm ▸ hx)) ⟨y, hy, e⟩
    obtain ⟨α₁, hα₁, agree₁⟩ := ih₁ hX (hY.move hp.isMove) (fun x mem h => ends x mem (.inl h)) between
    obtain ⟨α₂, hα₂, agree₂⟩ := ih₂ middle (hY.move hp.isMove) between
      fun x mem h => ends x mem (.inr (by rwa [image_image] at h))
    have agree : IsMove (U \ X) _ := agree₁.mul (agree₂.conj hk₁.isMove.univ.inv
      fun x h => ⟨hk₁.isMove.inv.mem_iff.2 h.1, fun mem => h.2 ⟨_, mem, by simp⟩⟩)
    exact avoids_of_conj move (hα₂.mul hα₁) (by simpa [mul_assoc] using agree) hp.isMove.inv
      fun x h => ⟨(hp.isMove.inv.mono fun _ h => h.1).mem_iff.2 h.1, fun mem => h.2 ⟨_, mem, by simp⟩⟩

end FourSphere.Sliding
