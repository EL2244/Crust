import MappingClasses.Closed.Pushing.Curves
import MappingClasses.Closed.Words.Routes
import MappingClasses.Compute.Lifts

/-!
# Doors and rooms

We call the lifts of a simple arc `ℓ` *doors*. They cut the Farey plane into *rooms*, which are the regions of
`Closed/Pushing`, and an oriented door belongs to the room on its left. The doors of a room form chains, and when the
punctures are filled in, each chain becomes one wall. Two rooms are then joined along a whole wall, and no longer by a
single door.

This file computes the translation along a chain, and restates what we know about regions in these terms.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable (T : Triangulation)

/-- The translation along the chain of doors to which `D` belongs, in a form that can be computed. -/
def along (D : Chord) : Perm Cusp :=
  let δ := (T.carryCusp D.2 D.1).1
  δ * (T.loop D.2 ^ (canFind_wholeTurns.run (T, D.2, δ⁻¹ D.2, D.1)).val)⁻¹

@[ptime] theorem liftTime_along {A : Type} {e : A → Tree} {T : A → Triangulation} {D : A → Chord} (hT : PTime e T)
    (hD : PTime e D) : LiftTime e fun a => (T a).along (D a) := by
  unfold along
  polytime

@[ptime] theorem ptime_smul_chord {A : Type} {e : A → Tree} {γ : A → Perm Cusp} {D : A → Chord} (hγ : LiftTime e γ)
    (hD : PTime e D) : PTime e fun a => γ a • D a := by
  simp only [smul_chord]
  polytime

/-- Among the walls of the room of the flag `X`, the one that passes through the cusp of `X`. It tells us in which room
of the closed surface the flag lies. -/
def anchor (ℓ X : Chord) : T.Circle :=
  T.wall (Classical.epsilon fun D => D ∈ T.arcs {ℓ} ∧ D.1 = X.1 ∧ SameRegion (T.arcs {ℓ}) D X)

variable {T}

/-- The point `z` lies on the left of the wall `w`, or is its forward end. For two walls of one curve, this says that
the room just to the left of `z` lies on the left of `w`. -/
def Circle.Faces (w z : T.Circle) : Prop := z = w ∨ Ccw w z w.rev

variable {ℓ D D' X Y Z : Chord} {γ : Perm Cusp}

theorem smul_mem_doors (hD : D ∈ T.arcs {ℓ}) (hγ : γ ∈ T.deck) : γ • D ∈ T.arcs {ℓ} := (sameArc_smul hγ D).mem_arcs hD

theorem bounds_of_doors (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (same : SameRegion (T.arcs {ℓ}) D D') :
    T.Bounds D D' := by
  rw [← arcs_singleton_eq hD] at hD' same
  exact ⟨hD', same⟩

theorem farey_of_mem_doors (hℓ : Farey ℓ.1 ℓ.2) (hD : D ∈ T.arcs {ℓ}) : Farey D.1 D.2 := by
  obtain ⟨_, rfl, ⟨γ, hγ, h₁, h₂⟩ | ⟨γ, hγ, h₁, h₂⟩⟩ := hD <;> rw [← h₁, ← h₂]
  exacts [hℓ.map (deck_le_modular hγ), hℓ.symm.map (deck_le_modular hγ)]

theorem sameRegion_next (hℓ : Farey ℓ.1 ℓ.2) {x y z : Cusp} (t : FareyTriangle x y z) :
    SameRegion (T.arcs {ℓ}) (x, y) (y, z) :=
  fun _ hE => t.onLeft_next (farey_of_mem_doors hℓ hE)

/-- A room has only one door that leads towards a given flag. -/
theorem IsArc.eq_of_not_onLeft (hℓ : T.IsArc ℓ) (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ})
    (same : SameRegion (T.arcs {ℓ}) D D') (ne : Z.1 ≠ Z.2) (h : ¬ OnLeft D Z) (h' : ¬ OnLeft D' Z) : D = D' := by
  rw [Prod.ext_iff]
  by_picture [hℓ.lifted.ne hD, hℓ.lifted.ne hD', hℓ.lifted.not_linked hD hD', (same D hD).1 (onLeft_self D),
    (same D' hD').2 (onLeft_self D'), h, h', ne]

variable [T.IsClosed] {w z : T.Circle}

theorem carryCusp_apply_of_isClosed (p q : Cusp) : (T.carryCusp p q).1 p = q :=
  carryCusp_apply (puncture_eq_iff.2 (T.exists_deck_apply p q))

/-- The translation along the chain of `D` is the curve that runs beside `D` on its left. -/
theorem IsArc.along_eq (hD : T.IsArc D) : T.along D = T.beside D.swap := by
  have mem := T.carryCusp_mem D.2 D.1
  have takes := T.carryCusp_apply_of_isClosed D.2 D.1
  dsimp only [along]
  generalize (T.carryCusp D.2 D.1).1 = δ at *
  have ne : δ⁻¹ D.2 ≠ D.2 := fun h => hD.ne (takes ▸ (Perm.inv_eq_iff_eq.1 h).symm)
  obtain ⟨low, high⟩ := canFind_wholeTurns.spec (T, D.2, δ⁻¹ D.2, D.1) ⟨ne, hD.ne⟩
  generalize (canFind_wholeTurns.run _).val = j at *
  obtain ⟨hβ, -, before, after⟩ := hD.swap.runsBeside
  have apply_eq : T.beside D.swap D.2 = D.1 := hD.swap.beside_apply
  obtain ⟨k, eq⟩ := exists_eq_zpow_loop (p := D.2) (mul_mem (inv_mem hβ) mem)
    (by rw [Perm.mul_apply, takes, Perm.inv_eq_iff_eq, apply_eq])
  rw [← eq_mul_inv_iff_mul_eq] at eq
  simp only [Prod.fst_swap, apply_eq, eq, Perm.mul_apply] at before after
  rw [← Perm.mul_apply, ← zpow_one_add] at after
  have : k < j + 1 := (T.ccw_zpow_loop_iff ne).1 (before.trans high)
  have : j < 1 + k := (T.ccw_zpow_loop_iff ne).1 (by by_picture [low, after, (T.ccw_zpow_loop_iff ne).2 (lt_add_one j)])
  obtain rfl : j = k := by omega
  rw [← inv_inv (T.beside _), eq]
  simp

theorem IsArc.isCurve_along (hD : T.IsArc D) : T.IsCurve (T.along D) := hD.along_eq ▸ hD.swap.isCurve_beside

theorem IsArc.along_zpow_mem (hD : T.IsArc D) (k : ℤ) : T.along D ^ k ∈ T.deck := zpow_mem hD.isCurve_along.mem k

theorem IsArc.along_apply (hD : T.IsArc D) : T.along D D.2 = D.1 := hD.along_eq ▸ hD.swap.beside_apply

theorem IsArc.mem_leftOf_along (hD : T.IsArc D) : D.1 ∈ leftOf (T.along D) :=
  hD.along_eq ▸ hD.runsBeside_swap.mem_leftOf

theorem IsArc.along_smul (hD : T.IsArc D) (hγ : γ ∈ T.deck) : T.along (γ • D) = γ * T.along D * γ⁻¹ := by
  rw [hD.along_eq, (hD.map (.of_mem hγ)).along_eq]
  exact hD.swap.beside_smul (.of_mem hγ)

theorem IsArc.along_zpow_smul (hD : T.IsArc D) (k : ℤ) : T.along (T.along D ^ k • D) = T.along D := by
  rw [hD.along_smul (hD.along_zpow_mem k), (Commute.zpow_self _ k).mul_inv_cancel]

theorem IsArc.axis_along (hD : T.IsArc D) : T.axis (T.along D) = (T.wall D).rev :=
  hD.along_eq ▸ hD.swap.axis_beside.trans hD.wall_swap

theorem IsArc.push_along (hD : T.IsArc D) : T.push (T.along D) = (T.wall D).push⁻¹ := by
  rw [← hD.isCurve_along.push_axis, hD.axis_along, Circle.push_rev]

/-- No triangle has two sides over the same edge, so the next edge at a cusp leads into the room. -/
theorem inSector_apex (hD : Farey D.1 D.2) : T.InSector D (apex D.1 D.2) := by
  have arc : T.IsArc D := isArc_of_farey hD
  have t := hD.triangle
  have edge := farey_of_mem_doors hD (arc.sameArc_previous.mem_arcs (self_mem_arcs D))
  have ne : T.previous D ≠ apex D.1 D.2 := fun eq => by
    obtain ⟨γ, hγ, h₁, h₂⟩ := arc.sameArc_previous
    have same := under_apply hγ D.1 D.2
    rw [h₁, h₂, eq, under_next t.rotate.rotate] at same
    exact T.next_ne _ same.symm
  exact ⟨t.ccw, by by_picture [t.ccw, arc.ccw_previous, ne, edge.not_linked t.rotate.farey]⟩

theorem Circle.faces_rev : w.rev.Faces z ↔ ¬ w.Faces z := by
  rw [Faces, rev_rev]
  by_picture [w.rev_ne]

namespace IsArc

variable (hℓ : T.IsArc ℓ)
include hℓ

theorem sameRegion_along (hD : D ∈ T.arcs {ℓ}) (k : ℤ) : SameRegion (T.arcs {ℓ}) D (T.along D ^ k • D) :=
  (hℓ.of_mem_arcs hD).along_eq ▸ (zpow_mem (hℓ.beside_swap_mem_regionGroup hD) k).2

theorem exists_along_zpow (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (eq : T.along D' = T.along D) :
    ∃ k : ℤ, D' = T.along D ^ k • D := by
  rw [(hℓ.of_mem_arcs hD).along_eq] at eq ⊢
  obtain ⟨k, eq⟩ := (hℓ.of_mem_arcs hD).swap.exists_zpow_smul_eq (hℓ.of_mem_arcs hD').swap
    (hℓ.lifted.isArcSystem.apart _ (swap_mem_arcs hD') _ (swap_mem_arcs hD)) ((hℓ.of_mem_arcs hD').along_eq ▸ eq)
  exact ⟨k, congrArg Prod.swap eq⟩

theorem wall_mem_walls_point (hD : D ∈ T.arcs {ℓ}) : T.wall D ∈ (T.point ℓ).walls :=
  ⟨_, push_mem_pi (T.position_mem D.1),
    ((hℓ.mem_arcs_iff_point (hℓ.of_mem_arcs hD)).1 hD).imp (congrArg _) (congrArg _)⟩

/-- The curves along the doors of a room bound one region. -/
theorem along_mem_walls (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (same : SameRegion (T.arcs {ℓ}) D D') :
    T.along D' ∈ walls (regionRight (T.pushOffs ℓ) (T.along D)) := by
  rw [(hℓ.of_mem_arcs hD).along_eq, ← hℓ.pushOffs_eq hD, (hℓ.of_mem_arcs hD).mem_walls_iff_bounds]
  exact ⟨D', bounds_of_doors hD hD' same, (hℓ.of_mem_arcs hD').along_eq.symm⟩

/-- Different chains of a room become adjacent walls. -/
theorem adjacent_of_along_ne (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (same : SameRegion (T.arcs {ℓ}) D D')
    (ne : T.along D ≠ T.along D') : (T.wall D).Adjacent (T.wall D') := by
  have bounds := bounds_of_doors hD hD' same
  rw [(hℓ.of_mem_arcs hD).along_eq, (hℓ.of_mem_arcs hD').along_eq] at ne
  exact (hℓ.of_mem_arcs hD).adjacent_iff_bounds.2
    ⟨((bounds.beside_eq_or_facing (hℓ.of_mem_arcs hD)).resolve_left ne.symm).1.ne₁₃.symm, D', bounds, rfl⟩

theorem exists_door (ne : X.1 ≠ X.2) : ∃ D ∈ T.arcs {ℓ}, D.1 = X.1 ∧ SameRegion (T.arcs {ℓ}) D X := by
  obtain ⟨q, mem, rfl | sector⟩ := hℓ.exists_sector ne.symm
  exacts [⟨X, mem, rfl, .refl X⟩, ⟨_, mem, rfl, sector.sameRegion hℓ mem⟩]

/-- No contractible loop but `1` keeps a room. So a room is not changed by filling in the punctures. -/
theorem eq_one_of_sameRoom (hγ : γ ∈ T.contractible) (ne : X.1 ≠ X.2)
    (same : SameRegion (T.arcs {ℓ}) X (γ • X)) : γ = 1 := by
  obtain ⟨D, hD, -, room⟩ := hℓ.exists_door ne
  have mem := contractible_le_deck hγ
  have keeps := bounds_of_doors hD (smul_mem_doors hD mem)
    (room.trans (same.trans (hℓ.lifted.sameRegion_smul room.symm mem)))
  exact keeps.eq_of_push_eq (.refl D) (hℓ.of_mem_arcs hD) mem (one_mem _) (by simp [push_of_mem_contractible hγ])

theorem along_eq_of_mem_leftOf (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (same : SameRegion (T.arcs {ℓ}) D D')
    {p : Cusp} (hp : p ∈ leftOf (T.along D)) (hp' : p ∈ leftOf (T.along D')) : T.along D = T.along D' :=
  have own := hℓ.along_mem_walls hD hD (.refl D)
  hℓ.isCurveSystem_pushOffs.eq_of_mem_walls (hℓ.isCurveSystem_pushOffs.isRegion_regionRight own.1.1) own
    (hℓ.along_mem_walls hD hD' same) hp hp'

/-- A cusp of a room that is not on the right of the curve along a chain is a cusp of that chain. -/
theorem exists_eq_along_zpow_apply (hD : D ∈ T.arcs {ℓ}) (ne : X.1 ≠ X.2) (room : SameRegion (T.arcs {ℓ}) X D)
    (mem : X.1 ∈ leftOf (T.along D)) : ∃ k : ℤ, X.1 = (T.along D ^ k) D.1 := by
  obtain ⟨E, hE, eq, same⟩ := hℓ.exists_door ne
  obtain ⟨k, rfl⟩ := hℓ.exists_along_zpow hD hE
    (hℓ.along_eq_of_mem_leftOf hE hD (same.trans room) (eq ▸ (hℓ.of_mem_arcs hE).mem_leftOf_along) mem)
  exact ⟨k, eq.symm⟩

theorem wall_eq_of_along_eq (hD : D ∈ T.arcs {ℓ}) (hD' : D' ∈ T.arcs {ℓ}) (eq : T.along D = T.along D') :
    T.wall D = T.wall D' := by
  simpa [(hℓ.of_mem_arcs hD).axis_along, (hℓ.of_mem_arcs hD').axis_along] using congrArg (fun γ => (T.axis γ).rev) eq

theorem anchor_eq (hD : D ∈ T.arcs {ℓ}) (eq : D.1 = X.1) (same : SameRegion (T.arcs {ℓ}) D X) :
    T.anchor ℓ X = T.wall D := by
  obtain ⟨mem, eq', same'⟩ := Classical.epsilon_spec
    (p := fun D : Chord => D ∈ T.arcs {ℓ} ∧ D.1 = X.1 ∧ SameRegion (T.arcs {ℓ}) D X) ⟨D, hD, eq, same⟩
  refine hℓ.wall_eq_of_along_eq mem hD (hℓ.along_eq_of_mem_leftOf mem hD (same'.trans same.symm)
    (hℓ.of_mem_arcs mem).mem_leftOf_along ?_)
  rw [eq', ← eq]
  exact (hℓ.of_mem_arcs hD).mem_leftOf_along

theorem anchor_door (hD : D ∈ T.arcs {ℓ}) : T.anchor ℓ D = T.wall D := hℓ.anchor_eq hD rfl (.refl D)

theorem anchor_smul (ne : X.1 ≠ X.2) (hγ : γ ∈ T.deck) : T.anchor ℓ (γ • X) = T.push γ (T.anchor ℓ X) := by
  obtain ⟨D, hD, eq, same⟩ := hℓ.exists_door ne
  rw [hℓ.anchor_eq hD eq same, ← wall_deck_smul hγ]
  exact hℓ.anchor_eq (smul_mem_doors hD hγ) (congrArg γ eq) (hℓ.lifted.sameRegion_smul same hγ)

theorem anchor_smul_of_contractible (ne : X.1 ≠ X.2) (hγ : γ ∈ T.contractible) : T.anchor ℓ (γ • X) = T.anchor ℓ X := by
  rw [hℓ.anchor_smul ne (contractible_le_deck hγ), push_of_mem_contractible hγ, Perm.one_apply]

/-- No wall passes through a room. -/
theorem faces_anchor (hw : w ∈ (T.point ℓ).walls) (hX : X.1 ≠ X.2) (hY : Y.1 ≠ Y.2) (same : SameRegion (T.arcs {ℓ}) X Y)
    (faces : w.Faces (T.anchor ℓ X)) : w.Faces (T.anchor ℓ Y) := by
  obtain ⟨D, hD, eq, room⟩ := hℓ.exists_door hX
  obtain ⟨D', hD', eq', room'⟩ := hℓ.exists_door hY
  rw [hℓ.anchor_eq hD eq room] at faces
  rw [hℓ.anchor_eq hD' eq' room']
  by_cases chain : T.along D = T.along D'
  · rwa [← hℓ.wall_eq_of_along_eq hD hD' chain]
  obtain ⟨-, facing, nearest⟩ := hℓ.adjacent_of_along_ne hD hD' (room.trans (same.trans room'.symm)) chain
  have mem : w ∈ (T.wall D).walls := by rwa [Circle.walls_eq (hℓ.wall_mem_walls_point hD)]
  have mem' : w ∈ (T.wall D').walls := by rwa [Circle.walls_eq (hℓ.wall_mem_walls_point hD')]
  have between := nearest w.rev (Circle.rev_mem_walls mem)
  have ends (x : T.Circle) := And.intro (Circle.rev_inj (x := x) (y := w)) (Circle.rev_eq_iff (x := x) (y := w))
  simp only [Circle.Nested, Circle.Facing, Circle.rev_rev] at between
  by_picture [facing, faces, Circle.not_transverse_of_mem_walls mem, Circle.not_transverse_of_mem_walls mem', between,
    ends (T.wall D), ends (T.wall D'), w.rev_ne]

end IsArc

end Triangulation

end MappingClasses
