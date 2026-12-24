import MappingClasses.Closed.Words.Passages

/-!
# The walls of a room

Every cusp lies on or behind one chain of a room, and so determines a wall. We call that wall, oriented with the room on
its right, the *shade* of the cusp. Shades come in the same cyclic order as their cusps, and the intervals behind them
are disjoint.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T : Triangulation}

/-- The point `t` lies on the left of the wall `s`, or is one of its ends. -/
def Circle.Covers (s t : T.Circle) : Prop := ¬ Ccw s.rev t s

variable (T) in
/-- The wall of the room of `K` behind which the cusp `p` lies. -/
def shade (ℓ K : Chord) (p : Cusp) : T.Circle :=
  (T.wall (Classical.epsilon fun D => D ∈ T.arcs {ℓ} ∧ SameRegion (T.arcs {ℓ}) K D ∧ p ∈ leftOf (T.along D))).rev

variable [T.IsClosed] {ℓ D K Y : Chord} {p q r x y : Cusp} {t t' w : T.Circle} (hℓ : Farey ℓ.1 ℓ.2)
include hℓ

theorem shade_eq (hD : D ∈ T.arcs {ℓ}) (room : SameRegion (T.arcs {ℓ}) K D) (behind : p ∈ leftOf (T.along D)) :
    T.shade ℓ K p = (T.wall D).rev := by
  obtain ⟨mem, room', behind'⟩ := Classical.epsilon_spec
    (p := fun D => D ∈ T.arcs {ℓ} ∧ SameRegion (T.arcs {ℓ}) K D ∧ p ∈ leftOf (T.along D)) ⟨D, hD, room, behind⟩
  have arc := T.isArc_of_farey hℓ
  rw [shade, arc.wall_eq_of_along_eq mem hD (arc.along_eq_of_mem_leftOf mem hD (room'.symm.trans room) behind' behind)]

theorem shade_fst (hY : Farey Y.1 Y.2) (room : SameRegion (T.arcs {ℓ}) K Y) : T.shade ℓ K Y.1 = (T.anchor ℓ Y).rev := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨D, hD, eq, same⟩ := arc.exists_door hY.ne
  rw [arc.anchor_eq hD eq same, ← eq, shade_eq hℓ hD (room.trans same.symm) (arc.of_mem_arcs hD).mem_leftOf_along]

variable (hK : Farey K.1 K.2)
include hK

variable (T) in
/-- Every cusp lies on or behind some chain of the room. -/
theorem exists_shade (p : Cusp) :
    ∃ D ∈ T.arcs {ℓ}, SameRegion (T.arcs {ℓ}) K D ∧ p ∈ leftOf (T.along D) ∧ T.shade ℓ K p = (T.wall D).rev := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨C, hC, -, same⟩ := arc.exists_door hK.ne
  obtain ⟨D, hD, room, mem⟩ := (arc.of_mem_arcs hC).exists_mem_leftOf_beside p
  rw [arcs_singleton_eq hC] at hD room
  rw [← (arc.of_mem_arcs hD).along_eq] at mem
  exact ⟨D, hD, same.symm.trans room, mem, shade_eq hℓ hD (same.symm.trans room) mem⟩

theorem shade_of_contractible {V : Chord} {ν : Perm Cusp} (hν : ν ∈ T.contractible)
    (room : SameRegion (T.arcs {ℓ}) V (ν • K)) (p : Cusp) : T.shade ℓ V (ν p) = T.shade ℓ K p := by
  have arc := T.isArc_of_farey hℓ
  have mem := contractible_le_deck hν
  obtain ⟨D, hD, same, behind, eq⟩ := T.exists_shade hℓ hK p
  rw [eq, ← wall_contractible_smul hν D]
  exact shade_eq hℓ (smul_mem_doors hD mem) (room.trans (arc.lifted.sameRegion_smul same mem))
    (by rwa [(arc.of_mem_arcs hD).along_smul mem, apply_mem_leftOf_conj (preservesOrder_of_mem mem)])

theorem shade_mem_walls (p : Cusp) : T.shade ℓ K p ∈ (T.point ℓ).walls :=
  let ⟨_, hD, _, _, eq⟩ := T.exists_shade hℓ hK p
  eq ▸ Circle.rev_mem_walls ((isArc_of_farey hℓ).wall_mem_walls_point hD)

theorem faces_shade (p : Cusp) : (T.shade ℓ K p).rev.Faces (T.anchor ℓ K) := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨D, hD, room, -, eq⟩ := T.exists_shade hℓ hK p
  rw [eq, Circle.rev_rev]
  exact arc.faces_anchor (arc.wall_mem_walls_point hD) (arc.lifted.ne hD) hK.ne room.symm (.inl (arc.anchor_door hD))

/-- Shades come in the same cyclic order as their cusps. -/
theorem ccw_of_shade (h : Ccw (T.shade ℓ K p) (T.shade ℓ K q) (T.shade ℓ K r)) : Ccw p q r := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨C, hC, -, same⟩ := arc.exists_door hK.ne
  have wall (p : Cusp) :
      ∃ β ∈ walls (regionRight (T.pushOffs C.swap) (T.beside C.swap)), p ∈ leftOf β ∧ T.shade ℓ K p = T.axis β := by
    obtain ⟨D, hD, room, behind, eq⟩ := T.exists_shade hℓ hK p
    rw [arc.pushOffs_eq (swap_mem_arcs hC), ← (arc.of_mem_arcs hC).along_eq]
    exact ⟨_, arc.along_mem_walls hC hD (same.trans room), behind, eq.trans (arc.of_mem_arcs hD).axis_along.symm⟩
  refine (ccw_or_ccw (mt (congrArg _) h.ne₁₂) (mt (congrArg _) h.ne₂₃) (mt (congrArg _) h.ne₁₃)).resolve_right
    fun other => ?_
  obtain ⟨⟨α, hα, hp, ep⟩, ⟨β, hβ, hq, eq⟩, γ, hγ, hr, er⟩ := wall p, wall q, wall r
  rw [ep, eq, er] at h
  by_picture [h, (arc.of_mem_arcs hC).swap.ccw_axis hβ hα hγ (mt (congrArg _) h.ne₁₂.symm) (mt (congrArg _) h.ne₁₃)
    (mt (congrArg _) h.ne₂₃.symm) hq hp hr other]

/-- The shades of two edges do not cross. -/
theorem not_linked_shade (h : Farey p q) (h' : Farey x y) :
    ¬ Linked (T.shade ℓ K p) (T.shade ℓ K q) (T.shade ℓ K x) (T.shade ℓ K y) := fun linked =>
  h.not_linked h'
    (linked.imp (.imp (ccw_of_shade hℓ hK) (ccw_of_shade hℓ hK)) (.imp (ccw_of_shade hℓ hK) (ccw_of_shade hℓ hK)))

/-- The intervals behind different walls of a room are disjoint. -/
theorem shade_eq_of_covers (h : (T.shade ℓ K p).Covers t) (h' : (T.shade ℓ K q).Covers t) :
    T.shade ℓ K p = T.shade ℓ K q := by
  obtain ⟨D, hD, room, -, eq⟩ := T.exists_shade hℓ hK p
  obtain ⟨E, hE, room', -, eq'⟩ := T.exists_shade hℓ hK q
  simp only [eq, eq', Circle.Covers, Circle.rev_rev] at h h' ⊢
  obtain same | facing :=
    (bounds_of_doors hD hE (room.symm.trans room')).eq_or_facing ((isArc_of_farey hℓ).of_mem_arcs hD)
  exacts [by rw [same], by by_picture [facing, h, h']]

/-- If a wall of the room covers one point behind the wall `w`, then it covers them all. -/
theorem not_faces_shade (hw : w ∈ (T.point ℓ).walls) (faces : w.Faces (T.anchor ℓ K)) (behind : ¬ w.Faces t)
    (covers : (T.shade ℓ K p).Covers t) (behind' : ¬ w.Faces t') : ¬ (T.shade ℓ K p).rev.Faces t' := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨D, hD, room, -, eq⟩ := T.exists_shade hℓ hK p
  have near := arc.faces_anchor hw hK.ne (arc.lifted.ne hD) room faces
  have apart := Circle.not_transverse_of_mem_walls ((Circle.walls_eq hw).symm ▸ arc.wall_mem_walls_point hD)
  rw [arc.anchor_door hD] at near
  simp only [eq, Circle.Covers, Circle.rev_rev] at covers ⊢
  obtain rfl | near := near
  · exact behind'
  by_picture [near, apart, Circle.rev_inj (x := T.wall D) (y := w), Circle.rev_eq_iff (x := T.wall D) (y := w),
    (T.wall D).rev_ne, behind, covers, behind']

end Triangulation

end MappingClasses
