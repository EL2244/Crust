import MappingClasses.Closed.Pushing.Birman

/-!
# Walls that are joined by simple arcs

Each corner of a region of an arc lies on a chain, and so on a wall. Let a simple arc run through the region from one
corner to another. We show that the walls of the two corners face each other, and that the walls at the corners of a
counterclockwise triangle of such arcs lie counterclockwise. This is the local step for `Regions`.

The directions at any cusp give a chart of the circle. The charts at the two ends of the joining arc differ by the push
along it, so most cases follow from the direction in which a push moves points. In the remaining case both ends of the
wall lie on one side of the arc. Then we slide a side of the region along the arc, and compare it with the other chords
at the same cusp.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation.Circle

variable {T : Triangulation} {g : Perm T.Circle} {x y : T.Circle}

theorem Facing.symm (h : x.Facing y) : y.Facing x := by by_picture [h]

variable [T.IsClosed]

theorem facing_apply_iff (hg : g ∈ T.mod) : (g x).Facing (g y) ↔ x.Facing y := by
  simp only [Facing, rev_apply hg, (preservesOrder_of_mem_mod hg).ccw_iff]

end Triangulation.Circle

namespace Pushing

open Triangulation

variable {T : Triangulation} [T.IsClosed] {E : Set Chord} {a b c d : Chord}

/-- A chord in the region on the left of `d` that arrives on the left of `d` ends at a corner of that region, which the
push moves back. -/
private theorem exists_parallel (hd : T.IsArc d) (hc : T.IsArc c) (apart : T.Apart c d)
    (same : SameRegion (T.arcs {d}) d c)
    (side : (T.point c).rev ∈ (T.point d).side) :
    ∃ u, T.InSector (c.2, u) c.1 ∧ T.slideOn d d c.2 = T.previous (c.2, u) ∧ T.slideOn d d u = c.2 := by
  obtain ⟨u, hu, eq, within⟩ := (T.point d).exists_lift_before hc.ne
  have sector := within.inSector hu hc.swap (eq ▸ hc.point_swap ▸ side)
  have arc := (point_eq_point_iff hd hu).1 eq.symm
  have mem := arc.mem_arcs (self_mem_arcs d)
  have back := hd.lifted.sameRegion_swap hc.ne (fun he => (forall_apart_iff (A := {d})).1 (by simpa) _ he)
    fun h => sector.notMem_arcs hd mem (swap_mem_arcs h)
  rw [hd.slideOn_congr (self_mem_arcs d) mem ((same.trans back).trans (sector.sameRegion hd mem).symm)]
  exact ⟨u, sector, Prod.ext_iff.1 (hd.slideOn_smul_self arc)⟩

/-- `a` and `b` are lifts of one arc, in either direction, and an arc of the system joins the sectors on their left. -/
structure Spans (T : Triangulation) (E : Set Chord) (a b : Chord) : Prop where
  lifted : T.IsLiftedSystem E
  mem : a ∈ E
  mem' : b ∈ E
  joined : (a.1, b.1) ∈ E
  sector : T.InSector a b.1
  sector' : T.InSector b a.1
  same : T.point b = T.point a ∨ T.point b = (T.point a).rev

namespace Spans

variable (h : Spans T E a b)
include h

theorem symm : Spans T E b a :=
  ⟨h.lifted, h.mem', h.mem, h.lifted.swap_mem h.joined, h.sector', h.sector, h.same.imp .symm fun eq => by simp [eq]⟩

omit [T.IsClosed] in
theorem isArc : T.IsArc a := h.lifted.isArcSystem.isArc h.mem

omit [T.IsClosed] in
theorem isArc_joined : T.IsArc (a.1, b.1) := h.lifted.isArcSystem.isArc h.joined

private theorem sides :
    Ccw (T.point a) (T.point (a.1, b.1)) (T.point a).rev ∧ Ccw (T.point b) (T.point (a.1, b.1)).rev (T.point b).rev :=
  ⟨h.sector.mem_side h.isArc h.isArc_joined, h.isArc_joined.point_swap ▸
    h.sector'.mem_side h.symm.isArc h.symm.isArc_joined⟩

/-- If `a` leaves on the left of the joining arc, then so does its reverse. In that case we can slide `b` to the corner
of `a`, and the side before `a` to the corner of `b`. -/
private theorem exists_slid (left : Ccw (T.point (a.1, b.1)) (T.point a) (T.point (a.1, b.1)).rev) :
    (∃ z, T.IsArc (a.1, z) ∧ T.wall (a.1, z) = T.wall b ∧ Ccw b.2 b.1 z) ∧
      ∃ z, T.IsArc (b.1, z) ∧ T.wall (b.1, z) = (T.wall a).rev ∧ Ccw (T.previous a) z a.1 := by
  have ha := h.isArc
  have hb := h.symm.isArc
  have hd := h.isArc_joined
  have sides := h.sides
  have eq := h.same.resolve_right fun eq => by rw [eq, Circle.rev_rev] at sides; by_picture [sides, left]
  have left' : Ccw (T.point (a.1, b.1)) (T.point a).rev (T.point (a.1, b.1)).rev := by
    rw [eq] at sides; by_picture [sides, left]
  have lift := hd.isLift_slideOn (self_mem_arcs _)
  have back : T.slideOn _ _ b.1 = a.1 := congrArg Prod.snd (hd.slideOn_smul_self (.refl _))
  constructor
  · have same : SameRegion (T.arcs {(a.1, b.1)}) (a.1, b.1) b := by
      refine hd.lifted.sameRegion_corner h.sector'.1.rotate.rotate (hd.lifted.not_linked (self_mem_arcs _))
        fun z hz between => ?_
      have order := ccw_point hb (hd.of_mem_arcs hz) hd.swap (by by_picture [h.sector'.1, between])
        (by by_picture [h.sector'.1, between]) (h.sector'.2.trans hb.ccw_previous_loop)
      by_picture [left, eq, hd.point_swap, (hd.mem_arcs_iff_point (hd.of_mem_arcs hz)).1 hz,
        show Ccw (T.point b) (T.point (b.1, z)) (T.point (a.1, b.1).swap) from order]
    obtain ⟨u, sector, moved, -⟩ :=
      exists_parallel hd hb (h.lifted.isArcSystem.apart _ h.mem' _ h.joined) same (eq ▸ left')
    have slid : T.slideOn (a.1, b.1) (a.1, b.1) • b = (a.1, T.previous (b.2, u)) := Prod.ext back moved
    exact ⟨_, slid ▸ hb.map lift, slid ▸ hd.wall_slideOn_smul hb, sector.2⟩
  · have side : T.point (a.1, T.previous a) ∈ (T.point (a.1, b.1)).side := ha.point_previous ▸ left'
    have within : T.WithinTurn a.1 b.1 (T.previous a) := ⟨.inr h.sector.2, ha.ccw_previous_loop.trans
      ((ccw_apply_iff_of_apply_eq (T.loop_mem _) (T.loop_apply_self _) ..).2 h.sector.1)⟩
    obtain ⟨u, sector, -, moved⟩ := exists_parallel hd ha.previous
      ((h.lifted.isArcSystem.apart _ h.mem _ h.joined).congr ha.sameArc_previous (.refl _)).swap_left
      ((within.inSector hd ha.previous side).sameRegion hd (self_mem_arcs _))
        (by rwa [ha.point_previous, Circle.rev_rev])
    have slid : T.slideOn (a.1, b.1) (a.1, b.1) • (b.1, u) = (a.1, T.previous a) := Prod.ext back moved
    have arc := (isArc_smul_iff lift).1 (slid ▸ ha.previous)
    refine ⟨u, arc, ?_, sector.1⟩
    rw [← hd.wall_slideOn_smul arc, slid, wall, wall, ha.point_previous,
      Circle.rev_apply (push_mem_mod (T.position_mem _))]

/-- The walls at the two ends of a simple arc face each other. -/
theorem facing : (T.wall a).Facing (T.wall b) := by
  wlog ordered : T.point b = T.point a → Ccw (T.point (a.1, b.1)) (T.point a) (T.point (a.1, b.1)).rev generalizing a b
  · refine (this h.symm fun eq => ?_).symm
    rw [show T.point (b.1, a.1) = _ from h.isArc_joined.point_swap, Circle.rev_rev]
    by_picture [eq, ordered, h.sides.1.ne₁₂, h.sides.2.ne₁₂, (T.point (a.1, b.1)).rev_ne]
  have chart := push_mem_mod (T.position_mem a.1)
  have push := (T.point (a.1, b.1)).push_mem_mod
  have moved : T.wall b = T.push (T.position a.1) ((T.point (a.1, b.1)).push (T.point b)) :=
    congrArg (· (T.point b)) h.isArc_joined.push_position_snd
  have sides := h.sides
  rw [moved, wall, Circle.facing_apply_iff chart, Circle.Facing, Circle.rev_apply push]
  rcases h.same with eq | eq <;> simp only [eq, Circle.rev_rev] at sides ⊢
  · obtain ⟨z, arc, wall_eq, ccw⟩ := (h.exists_slid (ordered eq)).1
    have unlinked := h.lifted.not_linked h.mem' (h.lifted.mem_of_sameArc h.isArc.sameArc_previous h.mem)
    have low : Ccw a.1 b.1 z := by by_picture [h.sector'.1, ccw]
    have high : Ccw a.1 z (T.previous a) := by by_picture [h.sector'.1, ccw, h.sector.2, unlinked]
    have inside : Ccw _ _ _ := InSector.mem_side ⟨h.sector.1.trans low, high⟩ h.isArc arc
    have after : Ccw (T.point a) _ _ :=
      ccw_point h.isArc h.isArc_joined arc h.sector.1 low (high.trans h.isArc.ccw_previous_loop)
    have other := preservesOrder_of_mem_mod push
      (show Ccw (T.point (a.1, b.1)) (T.point a).rev (T.point a) from sides.1.rotate)
    rw [(T.push (T.position a.1)).injective (wall_eq.trans moved), eq] at inside after
    rw [Circle.push_apply_self] at other
    by_picture [inside, after, other]
  · generalize T.point (a.1, b.1) = y, T.point a = x at sides
    by_picture [sides.1, y.ccw_push (y := x.rev) (show Ccw _ _ _ by by_picture [sides]),
      y.ccw_push_right (y := x) (by by_picture [sides])]

/-- If `a` leaves on the right of the joining arc, then seen from either corner, the wall of the other has an end on the
right of that arc. -/
private theorem ccw_ends (right : ¬ Ccw (T.point (a.1, b.1)) (T.point a) (T.point (a.1, b.1)).rev) :
    (Ccw (T.wall a) (T.wall b) (T.wall (a.1, b.1)) ∨ Ccw (T.wall a) (T.wall b).rev (T.wall (a.1, b.1))) ∧
      (Ccw (T.wall b) (T.wall (b.1, a.1)) (T.wall a).rev ∨ Ccw (T.wall b) (T.wall (b.1, a.1)) (T.wall a)) := by
  have sides := h.sides
  have swap : T.point (b.1, a.1) = _ := h.isArc_joined.point_swap
  have ends : Ccw (T.point (a.1, b.1)) (T.point (a.1, b.1)).rev (T.point a) ∧
      Ccw (T.point (b.1, a.1)) (T.point b).rev (T.point (b.1, a.1)).rev := by
    rcases h.same with eq | eq <;> simp only [swap, eq, Circle.rev_rev] at sides ⊢ <;>
      by_picture [sides, right, (T.point (a.1, b.1)).rev_ne]
  constructor
  · have chart := push_mem_mod (T.position_mem a.1)
    simp only [wall, show T.push (T.position b.1) = _ from h.isArc_joined.push_position_snd, Perm.mul_apply,
      Circle.rev_apply chart, Circle.rev_apply (Circle.push_mem_mod _), (preservesOrder_of_mem_mod chart).ccw_iff]
    exact h.same.imp (fun eq => by simpa [eq] using (Circle.ccw_push_right ends.1).rotate)
      fun eq => by simpa [eq] using (Circle.ccw_push_right ends.1).rotate
  · have chart := push_mem_mod (T.position_mem b.1)
    have : Ccw (T.point b) (T.point (b.1, a.1)) ((T.point (b.1, a.1)).push (T.point b).rev) := by
      by_picture [h.symm.sides.1, Circle.ccw_push ends.2]
    simp only [wall, show T.push (T.position a.1) = _ from h.symm.isArc_joined.push_position_snd, Perm.mul_apply,
      Circle.rev_apply chart, Circle.rev_apply (Circle.push_mem_mod _), (preservesOrder_of_mem_mod chart).ccw_iff]
    exact h.symm.same.imp (fun eq => by rwa [eq]) fun eq => by rwa [eq]

/-- The walls at the corners of a triangle lie counterclockwise. Each of the three joining arcs falls under
`exists_slid` or under `ccw_ends`. Two fall under the same, and we look from the corner between them. -/
theorem ccw_wall (h' : Spans T E b c) (h'' : Spans T E c a) (ccw : Ccw a.1 b.1 c.1) :
    Ccw (T.wall a) (T.wall b) (T.wall c) := by
  let Left (a b : Chord) := Ccw (T.point (a.1, b.1)) (T.point a) (T.point (a.1, b.1)).rev
  wlog alike : Left a b ↔ Left c a generalizing a b c
  · by_cases next : Left b c ↔ Left a b
    exacts [(this h' h'' h ccw.rotate next).rotate.rotate, (this h'' h h' ccw.rotate.rotate (by grind only)).rotate]
  suffices ∃ i j, (i = T.wall b ∨ i = (T.wall b).rev) ∧ (j = T.wall c ∨ j = (T.wall c).rev) ∧ Ccw (T.wall a) i j by
    obtain ⟨i, j, hi, hj, order⟩ := this
    by_picture [h.facing, h'.facing, h''.facing, hi, hj, order]
  have turn := h''.sector'.2.trans h.isArc.ccw_previous_loop
  by_cases left : Left a b
  · obtain ⟨z, hz, eq, pos⟩ := (h.exists_slid left).1
    obtain ⟨z', hz', eq', pos'⟩ := (h''.exists_slid (alike.1 left)).2
    have last : Ccw c.1 b.1 (T.previous c) := h'.sector'.2
    have unlinked := h.lifted.not_linked h.mem' (h.lifted.mem_of_sameArc h''.isArc.sameArc_previous h''.mem)
    obtain ⟨h₁, h₂, h₃⟩ : Ccw a.1 b.1 z ∧ Ccw a.1 z z' ∧ Ccw a.1 z' c.1 := by
      by_picture [ccw, h'.sector.1, last, unlinked, pos, pos']
    exact ⟨_, _, .inl eq, .inr eq', Triangulation.ccw_wall h.isArc hz hz' (h.sector.1.trans h₁) h₂ (h₃.trans turn)⟩
  · have corner : Ccw (T.wall a) _ _ :=
      Triangulation.ccw_wall h.isArc h.isArc_joined h''.symm.isArc_joined h.sector.1 ccw turn
    rcases (h.ccw_ends left).1 with before | before <;> rcases (h''.ccw_ends (mt alike.2 left)).2 with after | after <;>
      exact ⟨_, _, by simp, by simp, (before.trans corner).trans after⟩

end Spans

end Pushing

end MappingClasses
