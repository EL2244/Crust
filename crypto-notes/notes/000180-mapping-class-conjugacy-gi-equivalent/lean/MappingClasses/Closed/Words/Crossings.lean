import MappingClasses.Closed.Words.Views
import MappingClasses.Closed.Words.Minimal

/-!
# Intersection numbers on the closed surface

We push a crossing of two curves to the puncture. By `Minimal`, it then only remains to count the crossings of two arcs.

To find a crossing, let one curve be that of an edge `ℓ`, and let the wall `z` of the other cross it. The push along `z`
translates the tree of rooms, so `z` passes through the median of any room and its two neighbouring translates. The wall
of the median room that faces forwards crosses `z`, and bisection finds where the ray of `z` meets that wall.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

variable {T : Triangulation} [T.IsClosed] {u y z : T.Circle}

private theorem faces_zpow_push (z : T.Circle) (k : ℤ) (u t : T.Circle) :
    ((z.push ^ k) u).Faces ((z.push ^ k) t) ↔ u.Faces t := by
  have power := zpow_mem z.push_mem_mod k
  simp only [Circle.Faces, Circle.rev_apply power, (preservesOrder_of_mem_mod power).ccw_iff,
    (z.push ^ k).injective.eq_iff]

/-- An orbit of the push along `z` passes exactly once through a wall `u` that crosses `z`. -/
private theorem exists_last_faces (across : Ccw z u z.rev ∧ Ccw z.rev u.rev z) (ne : y ≠ z) (ne' : y ≠ z.rev) :
    ∃ k : ℤ, ∀ j : ℤ, u.Faces ((z.push ^ j) y) ↔ j ≤ k := by
  have mono {t : T.Circle} (h : u.Faces (z.push t)) : u.Faces t := by
    rw [← faces_zpow_push z 1, zpow_one, Circle.Faces, Circle.rev_apply (pi_le_mod z.push_mem_pi)]
    by_picture [across, Circle.ccw_push across.1, Circle.ccw_push_right across.2.rotate.rotate, h]
  have earlier : Antitone fun j : ℤ => u.Faces ((z.push ^ j) y) :=
    antitone_int_of_succ_le fun j h => mono (by rwa [← Perm.mul_apply, mul_self_zpow])
  obtain ⟨n, far⟩ := (Circle.eventually_ccw_pow_push (show Ccw u.rev z u by by_picture [across]) ne').exists
  obtain ⟨m, near⟩ :=
    (Circle.eventually_ccw_pow_push (y := y) (show Ccw u z.rev u.rev by by_picture [across]) (by simpa using ne)).exists
  have passed : ¬ u.Faces ((z.push ^ (n : ℤ)) y) := by rw [zpow_natCast]; by_picture [far]
  obtain ⟨k, faces, last⟩ := Int.exists_greatest_of_bdd (P := fun j => u.Faces ((z.push ^ j) y))
    ⟨n, fun j h => le_of_not_ge fun le => passed (earlier le h)⟩
    ⟨-m, .inr (by simpa [Circle.push_rev] using near)⟩
  exact ⟨k, fun j => ⟨last j, fun le => earlier le faces⟩⟩

/-- If `z` crosses some wall of `ℓ`, then it crosses the forward wall of the median room of three successive
translates. -/
private theorem transverse_shade {ℓ K : Chord} {p : Cusp}
    (hℓ : Farey ℓ.1 ℓ.2) (hK : Farey K.1 K.2) (hu : u ∈ (T.point ℓ).walls) (crosses : z.Transverse u)
    (hy : y ∈ (T.point ℓ).walls) (amid : T.IsAmid ℓ K (z.push⁻¹ y) y (z.push y))
    (covers : (T.shade ℓ K p).Covers (z.push y)) : z.Transverse (T.shade ℓ K p) := by
  have other {w : T.Circle} (hw : w ∈ (T.point ℓ).walls) : w ≠ z := fun eq =>
    Circle.not_transverse_of_mem_walls ((Circle.walls_eq hw).symm ▸ hu) (eq ▸ crosses)
  have other' {w : T.Circle} (hw : w ∈ (T.point ℓ).walls) : w ≠ z.rev :=
    mt Circle.rev_eq_iff.2 (other (Circle.rev_mem_walls hw))
  wlog across : Ccw z u z.rev ∧ Ccw z.rev u.rev z generalizing u
  · have across := Or.resolve_left crosses across
    exact this (Circle.rev_mem_walls hu) (.inl (by rwa [Circle.rev_rev])) (by rwa [Circle.rev_rev])
  have power (k : ℤ) := zpow_mem z.push_mem_pi k
  have faces (k : ℤ) {t : T.Circle} := faces_zpow_push z k u t
  -- The translates of `u` alternate with the orbit of `y`.
  obtain ⟨k, passes⟩ := exists_last_faces across (other hy) (other' hy)
  have side (i j : ℤ) : ((z.push ^ (i - k)) u).Faces ((z.push ^ j) y) ↔ j ≤ i := by
    rw [← add_sub_cancel (i - k) j, zpow_add, Perm.mul_apply, faces, passes]
    omega
  have wall (i : ℤ) := Circle.apply_mem_walls (power (i - k)) hu
  replace amid : T.IsAmid ℓ K ((z.push ^ (-1 : ℤ)) y) ((z.push ^ (0 : ℤ)) y) ((z.push ^ (1 : ℤ)) y) := by
    simpa using amid
  rw [← zpow_one z.push] at covers
  -- So the median room lies between two successive translates of `u`.
  have front : ((z.push ^ (0 - k)) u).Faces (T.anchor ℓ K) := by_contra fun h => by
    have := (amid _ (Circle.rev_mem_walls (wall 0)) (Circle.faces_rev.2 h)).1
    simp only [Circle.faces_rev, side] at this
    omega
  have back : ((z.push ^ (-1 - k)) u).rev.Faces (T.anchor ℓ K) := Circle.faces_rev.2 fun h => by
    have := (amid _ (wall (-1)) h).2.2
    simp only [side] at this
    omega
  -- Its forward wall covers the forward end of `z`, and not the other end.
  have ahead := (side 0 1).not.2 (by omega)
  have forth :=
    not_faces_shade (t' := (z.push ^ (0 - k)) z) hℓ hK (wall 0) front ahead covers (by rw [faces]; by_picture [across])
  have mem := T.shade_mem_walls hℓ hK p
  have rear : ¬ (T.shade ℓ K p).Covers ((z.push ^ (-1 - k)) z.rev) := fun h =>
    (amid _ (Circle.rev_mem_walls mem) (faces_shade hℓ hK p)).2.1.elim
      (not_faces_shade hℓ hK (Circle.rev_mem_walls (wall (-1))) back
        (by rw [Circle.faces_rev, faces]; by_picture [across]) h (by rw [Circle.faces_rev, side]; omega))
      (not_faces_shade hℓ hK (wall 0) front ahead covers ahead)
  rw [Circle.zpow_push_apply_self, Circle.faces_rev] at forth
  rw [Circle.zpow_push_apply_rev] at rear
  by_picture [forth, rear, other mem]

/-- So one can find a trail that ends on a wall that crosses `z`. -/
private theorem canFind_transverse_edge :
    CanFind (fun ((T, ℓ, z) : Triangulation × Chord × Chord) => T.IsClosed ∧ Farey ℓ.1 ℓ.2 ∧ T.IsArc z)
      fun (T, ℓ, z) (t : Trail) => (∃ p ∈ T.pi, (T.point z).Transverse (p (T.point ℓ))) →
        T.IsArc (⊤, t.1) ∧ (T.point z).Transverse (T.site (T.tip t) (T.point ℓ)) := by
  classical
  refine .bind (Q := fun (T, ℓ, z) (K : Chord) => Farey K.1 K.2 ∧
      T.IsAmid ℓ K ((T.point z).push⁻¹ (T.point ℓ)) (T.point ℓ) ((T.point z).push (T.point ℓ)))
    ⟨fun (T, ℓ, z) => T.medianRoom ℓ (T.doorAt ℓ (T.direction z.swap)) (T.doorAt ℓ ⊤) (T.doorAt ℓ (T.direction z)),
      by polytime, ?_⟩
    ⟨fun ((T, ℓ, z), K) =>
      let q := T.direction z
      let E := T.view ℓ K q
      if T.BehindWall ℓ E (T.view ℓ K ⊤).1 then (q, ⟨0⟩)
      else (Trail.change (fun t => T.BehindWall ℓ E (T.view ℓ K (T.tip t)).1) (q, ⟨weight ⊤ q + 1⟩) (q, ⟨0⟩)).1,
        by polytime, ?_⟩
  · rintro ⟨T, ℓ, z⟩ ⟨closed, hℓ, hz⟩
    have := T.isAmid_medianRoom hℓ (T.farey_doorAt hℓ (T.direction z.swap)) (T.farey_doorAt hℓ ⊤)
      (T.farey_doorAt hℓ (T.direction z))
    have site {a : Chord} (ha : T.IsArc a) : T.site (T.direction a) = (T.point a).push :=
      congrArg T.site ha.direction_eq
    rwa [anchor_doorAt hℓ, anchor_doorAt hℓ, anchor_doorAt hℓ, site hz, site hz.swap, hz.point_swap, Circle.push_rev,
      site_top] at this
  rintro ⟨⟨T, ℓ, z⟩, K⟩ ⟨⟨closed, hℓ, hz⟩, hK, amid⟩ ⟨p, hp, crosses⟩
  dsimp only
  rw [hz.direction_eq]
  generalize T.point z = x at *
  obtain ⟨hE, room, covers⟩ := T.isView hℓ hK x.1
  have test {p : Cusp} := T.behindWall_iff (p := p) hℓ hK hE room
  have transverse := transverse_shade hℓ hK ⟨p, hp, .inl rfl⟩ crosses (Circle.self_mem_walls _) amid (covers (.inl rfl))
  generalize T.view ℓ K x.1 = E at *
  have found {v : Cusp} (h : T.EndAt ℓ v (T.shade ℓ K E.1)) : x.Transverse (T.site v (T.point ℓ)) := by
    obtain eq | eq := h <;> rw [eq] at transverse
    exacts [transverse, by simpa only [Circle.Transverse, Circle.rev_rev] using Linked.swap_right transverse]
  split
  next base =>
    -- If that wall covers the wall through the base point as well, then the two are the same.
    have both := (T.isView hℓ hK ⊤).covers (.inl rfl)
    rw [test.1 base, site_top, Perm.one_apply] at both
    have faces := (amid _ (Circle.rev_mem_walls (shade_mem_walls hℓ hK E.1)) (faces_shade hℓ hK _)).2.2
    simp only [Circle.Faces, Circle.rev_rev] at faces
    refine ⟨x.isArc, ?_⟩
    rw [tip_zero]
    obtain (eq | h) | eq | h := faces
    · exact found (.inr (by simp [eq]))
    · exact absurd h both
    · have := found (v := x.1) (.inr (Circle.rev_eq_iff.2 eq).symm)
      rwa [site_top, Perm.one_apply, ← Circle.transverse_apply_iff (pi_le_mod x.push_mem_pi), x.push_apply_self]
    · exact absurd h (covers (.inl rfl))
  next base =>
    have tip : T.tip (x.1, ⟨weight ⊤ x.1 + 1⟩) = x.1 := by simpa using T.tip_eq (q := x.1) 0 le_rfl
    obtain ⟨arc, -, edge, before, after⟩ := changesAt (fun v => T.BehindWall ℓ E (T.view ℓ K v).1)
      (s := (x.1, ⟨weight ⊤ x.1 + 1⟩)) (t := (x.1, ⟨0⟩)) (fun _ _ => .rfl) x.isArc x.isArc
      (by rw [tip]; exact test.2 (shade_eq_of_covers hℓ hK ((T.isView hℓ hK _).covers (.inl rfl)) (covers (.inl rfl))))
      (by rwa [tip_zero])
    rw [test] at before after
    obtain ⟨F, -, hF, room, -, site, -⟩ := exists_edge_in_room hℓ hK edge (before ▸ Ne.symm after)
    exact ⟨arc, found (by rw [← before, shade_view hℓ hK hF room site]; exact endAt_shade hℓ hF room site)⟩

/-- If two curves cross, one can push some crossing to the puncture. This takes the place of Lemmas 8.4 and 8.5(c). -/
theorem canFind_transverse :
    CanFind (fun ((T, x, y) : Triangulation × Chord × Chord) => T.IsClosed ∧ T.IsArc x ∧ T.IsArc y)
      fun (T, x, y) (P : Lift) => IsLift T T P.1 ∧ T.act P.1 ∈ T.pi ∧
        ((∃ w ∈ (T.point y).walls, (T.point x).Transverse w) → (T.point x).Transverse (T.act P.1 (T.point y))) := by
  have search := canFind_push_of_edge (fun _ y x => x.Transverse y)
    (fun hφ _ _ => by simp only [Circle.Transverse, hφ.rev_circle, hφ.preservesOrder_circle.linked_iff])
    canFind_transverse_edge
  refine ⟨fun (T, x, y) => (search.run (T, y, x)).1, by polytime, ?_⟩
  rintro ⟨T, x, y⟩ ⟨closed, hx, hy⟩
  obtain ⟨⟨lift, mem, eq⟩, found⟩ := search.spec (T, y, x) ⟨closed, hy, hx⟩
  refine ⟨lift, eq ▸ push_mem_pi mem, ?_⟩
  rintro ⟨_, ⟨p, hp, rfl | rfl⟩, crosses⟩
  · exact found ⟨p, hp, crosses⟩
  · rw [← Circle.rev_apply (pi_le_mod hp), Circle.Transverse, Circle.rev_rev] at crosses
    exact found ⟨p, hp, crosses.swap_right⟩

/-- **Lemma 8.5(a).** Intersection numbers on the closed surface can be computed. -/
theorem canFind_inter :
    CanFind (fun ((T, x, y) : Triangulation × Chord × Chord) => T.IsClosed ∧ T.IsArc x ∧ T.IsArc y)
      fun (T, x, y) (n : Binary ℕ) => n.val = (T.point x).inter (T.point y) := by
  classical
  refine ⟨fun (T, x, y) =>
    let w := (canFind_transverse.run (T, x, y)).1 • y
    ⟨if Linked (T.direction x) (T.direction x.swap) (T.direction w) (T.direction w.swap) then
      (canFind_arcInter.run (T, x, w)).val + 1 else 0⟩, by polytime, ?_⟩
  rintro ⟨T, x, y⟩ ⟨closed, hx, hy⟩
  obtain ⟨lift, mem, found⟩ := canFind_transverse.spec (T, x, y) ⟨closed, hx, hy⟩
  have hw := hy.map lift
  have wall : _ ∈ (T.point y).walls := ⟨_, mem, .inl (act_point lift hy).symm⟩
  rw [act_point lift hy] at found
  dsimp only
  generalize (canFind_transverse.run _).1 • y = w at *
  have test : Linked (T.direction x) (T.direction x.swap) (T.direction w) (T.direction w.swap) ↔
      (T.point x).Transverse (T.point w) := by
    rw [hx.direction_eq, hw.direction_eq, hx.swap.direction_eq, hw.swap.direction_eq, hx.point_swap, hw.point_swap]
    rfl
  split
  next h =>
    rw [← Circle.inter_congr wall, (test.1 h).inter_eq, canFind_arcInter.spec (T, x, w) hw,
      arcInter_congr hx.sameArc_point hw.sameArc_point]
  next h =>
    rw [Circle.inter, show (T.point x).across (T.point y) = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun w hw => h (test.2 (found ⟨w, hw.1, .inl hw.2⟩))]
    simp

end MappingClasses
