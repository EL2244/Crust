import MappingClasses.Closed.Pieces.Canonical
import MappingClasses.Gluing.Charts
import MappingClasses.Gluing.Coefficient
import MappingClasses.Gluing.Twists

/-!
# The canonical reduction system of a Dehn twist

On every surface, closed or punctured, the canonical reduction system of a twist is the curve of the twist. The twist is
the identity on each piece, so no other curve is canonical, and it has infinite order, so some curve is.
-/

noncomputable section

namespace MappingClasses.Triangulation

open Equiv

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {d : Perm Cusp → ℤ} {P : Set (Perm Cusp) → Perm Cusp}
  {c : Cusp → Cusp} {γ : Perm Cusp} {a : Chord}

/-- A multitwist is the identity on each piece. -/
private theorem induces_one (h : T.TwistsRegions R d P) (piece : T.IsPiece R Y c) :
    Induces c c ((P (regionOf R c))⁻¹ * multitwist R d) 1 := fun x => by
  have mem := piece.embed_mem (Y.loop_mem (c x))
  have conj := h.conj_eq piece.isRegion mem <| (piece.exists_induces_iff piece (preservesOrder_of_mem mem)
    (piece.system.preserves mem)).1 ⟨_, piece.induces_embed (Y.loop_mem _)⟩
  have comm : Commute ((P (regionOf R c))⁻¹ * multitwist R d) (T.embed c (Y.loop (c x))) := by
    rw [Commute, SemiconjBy, mul_assoc, eq_mul_of_mul_inv_eq conj]
    simp [mul_assoc]
  rw [Perm.one_apply, piece.eq_iff_not_ccw,
    apply_mem_leftOf_of_commute (h.isLift.deck_mul (inv_mem (h.mem piece.isRegion))).preservesOrder comm.inv_right,
    ← piece.eq_iff_not_ccw]

/-- The twists about the curves of a system are independent. -/
private theorem eq_zero_of_multitwist_mem (h : T.IsTwisting R d) (trivial : multitwist R d ∈ T.deck) (hγ : γ ∈ R) :
    d γ = 0 := by
  obtain ⟨P, hP⟩ := h.exists_twistsRegions
  have hR := h.isCurveSystem
  have const {β} (hβ : β ∈ R) : P (regionRight R β) = multitwist R d := by
    obtain ⟨Y, c, piece, -, eq⟩ := hR.exists_piece_region (hR.isRegion_regionRight hβ)
    exact eq ▸ inv_mul_eq_one.1
      (piece.eq_one_of_induces (mul_mem (inv_mem (hP.mem piece.isRegion)) trivial) (induces_one hP piece))
  have one : γ ^ d γ = γ ^ (0 : ℤ) := by simpa [const hγ, const (hR.inv_mem γ hγ)] using hP.across γ hγ
  by_contra ne
  obtain ⟨-, eq⟩ | ⟨-, eq⟩ := (hR.isCurve γ hγ).eq_of_zpow_eq (hR.isCurve γ hγ) ne one <;> exact ne eq

theorem twist_eq : T.twist γ = multitwist (T.saturate {γ}) fun _ => 1 := by
  simp only [saturate, Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- A product of twists about disjoint curves determines these curves. -/
theorem IsCurveSystem.crs_multitwist (hR : T.IsCurveSystem R) : T.crs (multitwist R fun _ => 1) = R := by
  obtain ⟨P, h⟩ := (hR.isTwisting_const 1).exists_twistsRegions
  have reduction : T.IsReduction (multitwist R fun _ => 1) R := ⟨hR, h.preserves, fun Y c g piece hg => .inl <|
    (piece.isPeriodic_iff h.isLift hg).2 ⟨1, one_pos, _, T.deck.inv_mem (h.mem piece.isRegion), induces_one h piece⟩⟩
  refine ((isReduction_iff h.isLift hR h.preserves).1 reduction).antisymm fun γ hγ => by_contra fun no => ?_
  obtain ⟨φ, ⟨n, pos, mem⟩, right, left⟩ := reduction.isUntwisted h.isLift hγ no
  obtain ⟨Q, hQ⟩ := (hR.isTwisting_const (n * 1)).exists_twistsRegions
  rw [← zpow_natCast, h.multitwist_zpow] at mem
  have value {β} (hβ : β ∈ R) (fixes : FixesEnds φ (regionRight R β)) :
      (Q (regionRight R β))⁻¹ = φ * (multitwist R fun _ => n * 1)⁻¹ := by
    obtain ⟨Y, c, y, piece, side⟩ := hR.exists_piece_side hβ
    rw [← (piece.regionOf_eq_regionRight_iff hβ).2 ⟨y, side⟩]
    exact piece.eq_of_induces (T.deck.inv_mem (hQ.mem piece.isRegion)) mem (induces_one hQ piece)
      (by rwa [inv_mul_cancel_right, ← piece.fixesEnds_iff hβ side])
  have across := hQ.across γ hγ
  rw [inv_injective ((value (hR.inv_mem γ hγ) left).trans (value hγ right).symm)] at across
  obtain rfl := eq_one_of_pow_eq_one (hR.isCurve γ hγ).mem pos (by simpa using across)
  exact (hR.isCurve _ hγ).apply_ne ⊤ rfl

/-- On a punctured surface, the only canonical curve of a twist is the curve of the twist. -/
theorem IsCurve.crs_twist (hγ : T.IsCurve γ) : T.crs (T.twist γ) = T.saturate {γ} := by
  rw [twist_eq, hγ.isCurveSystem.crs_multitwist]

/-- A multitwist fixes an arc that its curves avoid. -/
theorem IsTwisting.act_point [T.IsClosed] (h : T.IsTwisting R d) (ha : T.IsArc a) (avoids : ∀ β ∈ R, T.Avoids β a) :
    T.act (multitwist R d) (T.point a) = T.point a := by
  rw [T.act_point h.isLift ha]
  refine (SameArc.point_eq ⟨_, h.twistShift_mem ⊤ a.1, (h.multitwist_apply _).symm,
    .trans ?_ (h.multitwist_apply _).symm⟩).symm
  rw [← h.twistShift_mul ⊤ a.1 a.2, twistShift_eq_one (x := a.1) (y := a.2) fun β hβ => avoids β hβ 1 (one_mem _),
    mul_one]

/-- The twist beside an arc fixes the arc, so its canonical curves on the closed surface come from the punctured one. -/
private theorem crs_twist_closed [T.IsClosed] (ha : T.IsArc a) :
    T.closedCrs (T.twist (T.beside a)) = (T.axis (T.beside a)).walls := by
  have system := ha.isCurveSystem_pushOffs
  have right : T.beside a ∈ T.pushOffs a := subset_saturate (.inl rfl)
  have left : T.beside a.swap ∈ T.pushOffs a := subset_saturate (.inr rfl)
  have hγ := system.isCurve _ right
  have sub : T.saturate {T.beside a} ⊆ T.pushOffs a := fun _ h => mem_pushOffs_iff.2 (.inl h)
  have lift := hγ.isLift_twist
  have h := hγ.isCurveSystem.isTwisting_const 1
  have fixed := h.act_point ha fun _ hβ => ha.avoids_of_mem_pushOffs (sub hβ)
  rw [← twist_eq] at fixed
  -- A power that became trivial would be a push along the arc, which twists on both of its sides.
  have infinite : ¬ T.ClosedPeriodic (T.twist (T.beside a)) := by
    classical
    rintro ⟨n, pos, trivial⟩
    obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push trivial (Perm.pow_apply_eq_self_of_apply_eq_self fixed n)
    have pushes := ha.isTwisting_pushTwists
    have twists : T.IsTwisting (T.pushOffs a) fun β => if β ∈ T.saturate {T.beside a} then n else 0 :=
      ⟨system, fun β _ => by simp only [hγ.isCurveSystem.inv_mem_iff],
        fun β _ δ hδ => by simp only [hγ.isCurveSystem.preserves hδ β]⟩
    have back : T.IsTwisting (T.pushOffs a) fun β => -k * T.pushTwists a β :=
      ⟨system, fun β hβ => by rw [pushes.inv β hβ], fun β hβ δ hδ => by rw [pushes.conj β hβ δ hδ]⟩
    rw [← ha.act_multitwist, ← act_zpow pushes.isLift, ← act_pow lift,
      act_eq_act_iff (lift.pow n) (pushes.isLift.zpow k),
      ← zpow_neg, pushes.multitwist_zpow, ← zpow_natCast, twist_eq, h.multitwist_zpow,
      twists.multitwist_congr hγ.isCurveSystem sub (fun β hβ => by simp [hβ]) (fun β _ hβ => ite_eq_right hβ),
      ← twists.multitwist_add back] at eq
    have zero {β} := eq_zero_of_multitwist_mem (γ := β) ⟨system,
      fun β hβ => congrArg₂ (· + ·) (twists.inv β hβ) (back.inv β hβ),
      fun β hβ δ hδ => congrArg₂ (· + ·) (twists.conj β hβ δ hδ) (back.conj β hβ δ hδ)⟩ eq
    have : k = 0 := by simpa [ha.beside_swap_notMem, pushTwists] using zero left
    simpa [this, pos.ne', subset_saturate (T := T) (Set.mem_singleton _)] using zero right
  have le := hγ.crs_twist.subset.trans sub
  have mem := ha.point_mem_closedCrs lift fixed infinite le
  rw [← (isWallSystem_closedCrs lift).image_curvesOver ha mem, ha.curvesOver_closedCrs lift fixed mem,
    Set.union_eq_left.2 le, ← ha.curvesOver_walls,
    (T.point a).isWallSystem_walls.image_curvesOver ha (Circle.self_mem_walls _),
    Circle.walls_eq ha.sameCurve_axis_beside.mem_walls]

/-- Every twist is the twist beside an arc. -/
theorem IsCurve.exists_twist_beside [T.IsClosed] (hγ : T.IsCurve γ) :
    ∃ a, T.IsArc a ∧ T.twist (T.beside a) = T.twist γ ∧ (T.axis (T.beside a)).walls = (T.axis γ).walls := by
  obtain ⟨a, ha, eq | eq⟩ := hγ.exists_beside
  · exact ⟨a, ha, by rw [eq], by rw [eq]⟩
  · exact ⟨a, ha, by simp [eq, twist, or_comm],
      by rw [eq, hγ.axis_inv, Circle.walls_eq (Circle.rev_mem_walls (Circle.self_mem_walls _))]⟩

/-- On a closed surface too, the only canonical curve of a twist is the curve of the twist. -/
theorem IsCurve.closedCrs_twist [T.IsClosed] (hγ : T.IsCurve γ) : T.closedCrs (T.twist γ) = (T.axis γ).walls := by
  obtain ⟨a, ha, twist, walls⟩ := hγ.exists_twist_beside
  rw [← twist, ← walls, crs_twist_closed ha]

/-- On the closed surface, a twist fixes every curve that does not cross its own. -/
theorem IsCurve.sameCurve_act_twist [T.IsClosed] (hγ : T.IsCurve γ) {x : T.Circle}
    (apart : ∀ y ∈ (T.axis γ).walls, ¬ x.Transverse y) : (T.act (T.twist γ) x).SameCurve x := by
  obtain ⟨a, ha, twist, walls⟩ := hγ.exists_twist_beside
  rw [← walls, Circle.walls_eq ha.sameCurve_axis_beside.mem_walls] at apart
  obtain ⟨δ, hδ, avoids, rfl⟩ := ha.exists_avoids apart
  have h := ha.isCurve_beside.isCurveSystem.isTwisting_const 1
  rw [← twist, twist_eq]
  exact (hδ.sameCurve_act_axis h.isLift).trans
    ((h.sameCurve hδ fun β hβ => (ha.avoids_iff hδ).1 avoids β (mem_pushOffs_iff.2 (.inl hβ))).axis hδ).symm

end MappingClasses.Triangulation
