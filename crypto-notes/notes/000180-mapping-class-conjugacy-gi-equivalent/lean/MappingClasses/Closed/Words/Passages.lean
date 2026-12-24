import MappingClasses.Closed.Words.Rooms
import MappingClasses.Closed.Words.Strips

/-!
# Passing through a room

A path on the closed surface can cross a wall by any of its doors. To single out one of them, we look at the wall by
which the path leaves the room again, and take the door that lies opposite that second wall, as one would drop a
perpendicular. We call this door the *foot* of the second wall. It does not depend on the door by which the second wall
is crossed. So choosing one door never disturbs the choice of the next.

Each wall lies between two rooms, and we let the one on the left of `ℓ` choose. A passage through a room is *settled* if
each door that this room chooses is the foot of the other end of the passage.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- A place at which a path enters or leaves a room. It is a door (`true`), or the triangle in which the path ends
(`false`). -/
abbrev Stop : Type := Chord × Bool

/-- The image of a stop under a deck transformation. -/
abbrev Stop.move (Y : Stop) (γ : Perm Cusp) : Stop := (γ • Y.1, Y.2)

namespace Triangulation

variable (T : Triangulation) (ℓ : Chord)

/-- The translation along the wall of a stop. The end of a path does not move. -/
def stride (Y : Stop) : Perm Cusp := if Y.2 then T.along Y.1 else 1

open Classical in
/-- This is `1` if `y` lies on the left of the axis of `β`, and `0` otherwise. -/
def countBehind (β : Perm Cusp) (y : Cusp) : ℤ := if y ∈ leftOf β then 1 else 0

theorem countBehind_conj {β γ : Perm Cusp} (order : PreservesOrder γ) (y : Cusp) :
    countBehind (γ * β * γ⁻¹) (γ y) = countBehind β y := by
  unfold countBehind
  rw [apply_mem_leftOf_conj order]

/-- The number of steps along the wall from the door `D` to the foot of `Y`. This is the strip in which `Y` lies, except
that a wall which meets two strips is counted in the later one. -/
def foot (D : Chord) (Y : Stop) : ℤ :=
  let k := strip (T.along D) (D.1, apex D.1 D.2) Y.1.1
  k + countBehind (T.stride Y) (modularPow (T.along D) k (apex D.1 D.2))

open Classical in
/-- The number of steps from `X` to the foot of `Y`, if `X` is a door that its room chooses, and `0` otherwise. -/
def shift (X Y : Stop) : ℤ := if X.2 ∧ T.SameArc ℓ X.1 then T.foot X.1 Y else 0

/-- The two stops are doors in the same wall. As in Britton's lemma, such a passage can be removed. -/
def Pinch (X Y : Stop) : Prop := X.2 ∧ Y.2 ∧ T.along X.1 = T.along Y.1

/-- The stop is an edge, and a lift of `ℓ` if it is marked as a door. -/
structure IsStop (Y : Stop) : Prop where
  farey : Farey Y.1.1 Y.1.2
  door : Y.2 → Y.1 ∈ T.arcs {ℓ}

/-- The two stops lie in one room, but not in one wall. -/
structure Passage (X Y : Stop) : Prop where
  left : T.IsStop ℓ X
  right : T.IsStop ℓ Y
  same : SameRegion (T.arcs {ℓ}) X.1 Y.1
  not_pinch : ¬ T.Pinch X Y

/-- Neither end of the passage has to move. -/
structure Settled (X Y : Stop) : Prop extends T.Passage ℓ X Y where
  shift_left : T.shift ℓ X Y = 0
  shift_right : T.shift ℓ Y X = 0

variable {T ℓ} {D : Chord} {X Y : Stop} {γ : Perm Cusp}

@[simp] theorem stride_door : T.stride (D, true) = T.along D := rfl
@[simp] theorem stride_end : T.stride (D, false) = 1 := rfl

theorem sameArc_swap_of_mem_doors (hℓ : Farey ℓ.1 ℓ.2) (hD : D ∈ T.arcs {ℓ}) :
    T.SameArc ℓ D.swap ↔ ¬ T.SameArc ℓ D := by
  refine ⟨fun h h' => not_sameArc_swap (h'.ne hℓ.ne) (h'.symm.trans h), fun h => ?_⟩
  obtain ⟨_, rfl, either⟩ := hD
  exact (either.resolve_left h).swap

theorem IsStop.move (h : T.IsStop ℓ Y) (hγ : γ ∈ T.deck) : T.IsStop ℓ (Y.move γ) :=
  ⟨h.farey.map (deck_le_modular hγ), fun door => smul_mem_doors (h.door door) hγ⟩

theorem IsStop.isArc (h : T.IsStop ℓ Y) : T.IsArc Y.1 := isArc_of_farey h.farey

theorem Passage.symm (h : T.Passage ℓ X Y) : T.Passage ℓ Y X :=
  ⟨h.right, h.left, h.same.symm, fun ⟨a, b, c⟩ => h.not_pinch ⟨b, a, c.symm⟩⟩

theorem Settled.symm (h : T.Settled ℓ X Y) : T.Settled ℓ Y X := ⟨h.toPassage.symm, h.shift_right, h.shift_left⟩

variable [T.IsClosed]

theorem IsStop.stride_mem (h : T.IsStop ℓ Y) : T.stride Y ∈ T.deck := by
  obtain ⟨D, _ | _⟩ := Y
  exacts [one_mem _, h.isArc.isCurve_along.mem]

theorem IsStop.stride_move (h : T.IsStop ℓ Y) (hγ : γ ∈ T.deck) : T.stride (Y.move γ) = γ * T.stride Y * γ⁻¹ := by
  obtain ⟨D, _ | _⟩ := Y
  exacts [by simp [stride], h.isArc.along_smul hγ]

/-- The next edge after a door crosses the axis of its chain. Its translates bound the strips that `foot` counts. -/
theorem edgeAcross_along (hD : Farey D.1 D.2) : EdgeAcross (T.along D) (D.1, apex D.1 D.2) :=
  have arc : T.IsArc D := isArc_of_farey hD
  have edge := hD.triangle.rotate.rotate.farey.symm
  ⟨arc.isCurve_along.isHyperbolic, edge, arc.mem_leftOf_along,
    arc.along_eq ▸ (inSector_apex hD).notMem_leftOf arc (isArc_of_farey edge)⟩

theorem foot_end (D E : Chord) : T.foot D (E, false) = strip (T.along D) (D.1, apex D.1 D.2) E.1 := by
  simp [foot, countBehind, leftOf]

/-- A cusp of the wall is its own foot. -/
theorem foot_of_eq (hD : Farey D.1 D.2) {E : Chord} {k : ℤ} (eq : E.1 = (T.along D ^ k) D.1) :
    T.foot D (E, false) = k := by
  rw [foot_end, eq, (edgeAcross_along hD).strip_zpow_apply, (edgeAcross_along hD).strip_start, zero_add]

theorem foot_move (hD : Farey D.1 D.2) (hY : T.IsStop ℓ Y) (hγ : γ ∈ T.deck) :
    T.foot (γ • D) (Y.move γ) = T.foot D Y := by
  have rung := T.edgeAcross_along hD
  have m := deck_le_modular hγ
  simp only [foot, (isArc_of_farey hD).along_smul hγ, hY.stride_move hγ]
  simp [smul_chord, modular.apex_apply m hD, rung.strip_conj m, modularPow_eq rung.isHyperbolic.mem_modular,
    modularPow_eq (rung.conj m).isHyperbolic.mem_modular, conj_zpow, countBehind_conj (preservesOrder_of_mem hγ)]

theorem foot_move_along (hD : Farey D.1 D.2) (hY : T.IsStop ℓ Y) (k : ℤ) :
    T.foot D (Y.move (T.along D ^ k)) = T.foot D Y + k := by
  have rung := T.edgeAcross_along hD
  have mem := (T.isArc_of_farey hD).along_zpow_mem k
  simp only [foot, hY.stride_move mem]
  simp only [smul_chord, rung.strip_zpow_apply, modularPow_eq rung.isHyperbolic.mem_modular, add_comm _ k, zpow_add,
    Perm.mul_apply, countBehind_conj (preservesOrder_of_mem mem)]
  omega

namespace Passage

theorem move (h : T.Passage ℓ X Y) (hγ : γ ∈ T.deck) : T.Passage ℓ (X.move γ) (Y.move γ) := by
  refine ⟨h.left.move hγ, h.right.move hγ, fun e he => ?_, fun ⟨a, b, eq⟩ => h.not_pinch ⟨a, b, ?_⟩⟩
  · have := h.same (γ⁻¹ • e) (smul_mem_doors he (inv_mem hγ))
    rwa [← onLeft_smul (preservesOrder_of_mem hγ), ← onLeft_smul (f := Y.1) (preservesOrder_of_mem hγ),
      smul_inv_smul] at this
  · rwa [h.left.isArc.along_smul hγ, h.right.isArc.along_smul hγ, mul_left_inj, mul_right_inj] at eq

theorem shift_move (h : T.Passage ℓ X Y) (hγ : γ ∈ T.deck) : T.shift ℓ (X.move γ) (Y.move γ) = T.shift ℓ X Y := by
  have : T.SameArc ℓ (γ • X.1) ↔ T.SameArc ℓ X.1 := ⟨(·.trans (sameArc_smul hγ _).symm), (·.trans (sameArc_smul hγ _))⟩
  classical exact if_congr (and_congr_right fun _ => this) (foot_move h.left.farey h.right hγ) rfl

variable (h : T.Passage ℓ X Y) (hℓ : Farey ℓ.1 ℓ.2) (k : ℤ)
include h

/-- Moving a door along its wall brings it nearer to the foot. -/
theorem shift_stride_left :
    T.shift ℓ (X.move (T.stride X ^ k)) Y = 0 ↔ (X.2 ∧ T.SameArc ℓ X.1 → k = T.shift ℓ X Y) := by
  obtain ⟨D, _ | _⟩ := X
  · simp [shift]
  have mem := h.left.isArc.along_zpow_mem
  have same : T.SameArc ℓ (T.along D ^ k • D) ↔ T.SameArc ℓ D :=
    ⟨(·.trans (sameArc_smul (mem k) _).symm), (·.trans (sameArc_smul (mem k) _))⟩
  have := foot_move h.left.farey (h.right.move (mem (-k))) (mem k)
  rw [foot_move_along h.left.farey h.right] at this
  simp only [Stop.move, zpow_neg, smul_inv_smul] at this
  by_cases side : T.SameArc ℓ D <;> simp only [shift, stride_door, same, side, this] <;> simp
  omega

include hℓ

theorem stride_right : T.Passage ℓ X (Y.move (T.stride Y ^ k)) := by
  obtain ⟨D, _ | _⟩ := Y
  · simpa [Stop.move] using h
  exact ⟨h.left, h.right.move (zpow_mem h.right.stride_mem k),
    h.same.trans ((isArc_of_farey hℓ).sameRegion_along (h.right.door rfl) k),
    fun ⟨a, b, eq⟩ => h.not_pinch ⟨a, b, eq.trans (h.right.isArc.along_zpow_smul k)⟩⟩

/-- The foot of a wall does not depend on the door. The interval behind the wall is disjoint from its translates, so it
holds the end of at most one of the edges that bound the strips. -/
theorem shift_stride_right : T.shift ℓ X (Y.move (T.stride Y ^ k)) = T.shift ℓ X Y := by
  obtain ⟨D, _ | _⟩ := X
  · simp [shift]
  obtain ⟨E, _ | _⟩ := Y
  · simp [Stop.move]
  have arc := T.isArc_of_farey hℓ
  have rung := T.edgeAcross_along h.left.farey
  have hβ := h.right.isArc.isCurve_along
  have hD := h.left.door rfl
  have hE := h.right.door rfl
  dsimp only at rung hβ hD hE
  have outside (j : ℤ) : (T.along D ^ j) D.1 ∉ leftOf (T.along E) := fun mem => h.not_pinch
    ⟨rfl, rfl, arc.along_eq_of_mem_leftOf hD hE h.same ((rung.isHyperbolic.zpow_apply_mem_leftOf j).2 rung.left) mem⟩
  have once (j : ℤ) (mem : (T.along D ^ j) (apex D.1 D.2) ∈ leftOf (T.along E)) :
      (T.along D ^ (j + 1)) (apex D.1 D.2) ∉ leftOf (T.along E) := by
    have ne : T.along D ≠ T.along E := fun eq => h.not_pinch ⟨rfl, rfl, eq⟩
    rw [add_comm, zpow_one_add, Perm.mul_apply]
    rw [(arc.of_mem_arcs hD).along_eq, (arc.of_mem_arcs hE).along_eq] at ne mem ⊢
    exact arc.apply_notMem_leftOf_beside hD hE h.same ne mem
  -- An edge that passes between two cusps behind the wall of `E` ends behind that wall.
  have key {z z' : Cusp} (hz : z ∈ leftOf (T.along E)) (hz' : z' ∈ leftOf (T.along E)) {j : ℤ}
      (le : strip (T.along D) (D.1, apex D.1 D.2) z ≤ j) (lt : j < strip (T.along D) (D.1, apex D.1 D.2) z') :
      (T.along D ^ j) (apex D.1 D.2) ∈ leftOf (T.along E) := by_contra fun out => by
    have behind := mt rung.lt_strip.2 le.not_gt
    by_picture [rung.lt_strip.1 lt, behind, hβ.isHyperbolic.not_linked hz hz' (outside j) out,
      ne_of_mem_of_not_mem hz out, ne_of_mem_of_not_mem hz (outside j)]
  have first := h.right.isArc.mem_leftOf_along
  have second := (hβ.isHyperbolic.zpow_apply_mem_leftOf k).2 first
  have forth := @key _ _ first second
  have back := @key _ _ second first
  have same : T.stride (Stop.move (E, true) (T.along E ^ k)) = T.along E := h.right.isArc.along_zpow_smul k
  simp only [shift, foot, stride_door (D := E), same, modularPow_eq rung.isHyperbolic.mem_modular]
  simp only [smul_chord] at forth back ⊢
  generalize strip _ _ E.1 = i at forth back ⊢
  generalize strip _ _ ((T.along E ^ k) E.1) = j at forth back ⊢
  congr 1
  obtain lt | rfl | lt := lt_trichotomy i j
  · have mem := forth le_rfl lt
    obtain rfl : j = i + 1 := by_contra fun _ => once i mem (forth (by omega) (by omega))
    simp [countBehind, ite_eq_left mem, ite_eq_right (once i mem)]
  · rfl
  · have mem := back le_rfl lt
    obtain rfl : i = j + 1 := by_contra fun _ => once j mem (back (by omega) (by omega))
    simp [countBehind, ite_eq_left mem, ite_eq_right (once j mem)]

end Passage

theorem Settled.move (h : T.Settled ℓ X Y) (hγ : γ ∈ T.deck) : T.Settled ℓ (X.move γ) (Y.move γ) :=
  ⟨h.toPassage.move hγ, (h.shift_move hγ).trans h.shift_left, (h.symm.shift_move hγ).trans h.shift_right⟩

/-- The ends of a passage can move along their walls independently. It is settled when those that have to move have done
so. -/
theorem Passage.settled_iff (h : T.Passage ℓ X Y) (hℓ : Farey ℓ.1 ℓ.2) (i j : ℤ) :
    T.Settled ℓ (X.move (T.stride X ^ i)) (Y.move (T.stride Y ^ j)) ↔
      (X.2 ∧ T.SameArc ℓ X.1 → i = T.shift ℓ X Y) ∧ (Y.2 ∧ T.SameArc ℓ Y.1 → j = T.shift ℓ Y X) := by
  have first := (h.symm.stride_right hℓ i).symm
  rw [← h.shift_stride_left, ← h.symm.shift_stride_left, ← first.shift_stride_right hℓ j,
    ← (h.stride_right hℓ j).symm.shift_stride_right hℓ i]
  exact ⟨fun h => ⟨h.shift_left, h.shift_right⟩, fun h => ⟨first.stride_right hℓ j, h.1, h.2⟩⟩

end Triangulation

end MappingClasses
