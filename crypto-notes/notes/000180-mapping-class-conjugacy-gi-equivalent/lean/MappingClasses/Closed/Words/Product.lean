import MappingClasses.Closed.Words.Normal
import MappingClasses.Closed.Words.Routes
import MappingClasses.Frames.Crossings

/-!
# The product of two normal paths

Two normal paths from one triangle run together up to some room, and there they part. If they leave by different doors
of the same wall, we slide one door to the other. In the next room they leave by different walls, since their doors were
different feet. Then two more doors have to slide, and the path between the two ends is normal. The same steps show that
normal paths are unique.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable (T : Triangulation) (ℓ : Chord)

/-- The test whether two triangles lie in one room. -/
def SameRoom (X Y : Chord) : Prop := canFind_apart.run (T, (farCorner X Y, farCorner Y X), ℓ)

open Classical in
/-- Where the path from `K` to `Z` leaves its first room. -/
def exit (K Z : Chord) : Stop := if T.SameRoom ℓ K Z then (Z, false) else (lostAt (T.SameRoom ℓ K) K Z, true)

open Classical in
/-- A triangle of the room in which the paths from `M` to `A` and to `Z` part for good. If a door has to slide first,
then `Z` moves with it, so we return its new position too. -/
def parting (M A Z : Chord) : Chord × Chord :=
  let K := medianTriangle M A Z
  let X := T.exit ℓ K A
  let Y := T.exit ℓ K Z
  if T.Pinch X Y then (X.1.swap, T.detour Y (T.foot Y.1 (X.1, false)) • Z) else (K, Z)

/-- Given normal paths from `M` to `A` and to `Z`, this computes `T.straighten ℓ A Z`. -/
def joinPaths (M A Z : Chord) : Chord :=
  let P := T.parting ℓ M A Z
  let X := T.exit ℓ P.1 A
  let Y := T.exit ℓ P.1 P.2
  (T.detour X (T.shift ℓ X Y))⁻¹ • T.detour Y (T.shift ℓ Y X) • P.2

/-- The end of the normal path from `A` that is homotopic, on the closed surface, to the path from `A` to `Z`. -/
def straighten (A Z : Chord) : Chord :=
  Classical.epsilon fun Z' => T.Normal ℓ (A, false) Z' ∧ ∃ ν ∈ T.contractible, ν • Z = Z'

@[polytime] theorem polyDecidable_sameRoom :
    PolyDecidable {p : Triangulation × Chord × Chord × Chord | p.1.SameRoom p.2.1 p.2.2.1 p.2.2.2} := by
  have : PolyTime fun p : Chord × Chord => farCorner p.1 p.2 := by polytime
  polytime

@[polytime] theorem polyTime_exit :
    PolyTime fun p : Triangulation × Chord × Chord × Chord => p.1.exit p.2.1 p.2.2.1 p.2.2.2 := by
  polytime

@[ptime] theorem btime_foot {α : Type} {e : α → Tree} {T : α → Triangulation} {D : α → Chord} {Y : α → Stop}
    (hT : PTime e T) (hD : PTime e D) (hY : PTime e Y) : BTime e fun a => (T a).foot (D a) (Y a) := by
  simp only [foot, leftOf, Set.mem_ofPred_eq]
  polytime

@[ptime] theorem liftTime_detour {α : Type} {e : α → Tree} {T : α → Triangulation} {Y : α → Stop} {k : α → ℤ}
    (hT : PTime e T) (hY : PTime e Y) (hk : BTime e k) : LiftTime e fun a => (T a).detour (Y a) (k a) := by
  simp only [detour, stride]
  polytime

@[polytime] theorem polyTime_joinPaths : PolyTime fun p : Triangulation × Chord × Chord × Chord × Chord =>
    p.1.joinPaths p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have : PolyTime fun p : Triangulation × Chord × Chord × Chord × Chord =>
      p.1.parting p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    polytime
  polytime

variable {T ℓ} {A D K M Z Z' : Chord} {X Y : Stop} {ν γ : Perm Cusp} (hℓ : Farey ℓ.1 ℓ.2)
include hℓ

theorem sameRoom_iff (hK : Farey K.1 K.2) (hZ : Farey Z.1 Z.2) : T.SameRoom ℓ K Z ↔ SameRegion (T.arcs {ℓ}) K Z := by
  have crossed {E : Chord} := mem_edgesCrossed_farCorner (E := E) hK hZ
  refine (canFind_apart.spec (T, _, ℓ) (isArc_of_farey hℓ)).trans <|
    (forall_eq.symm.trans (forall_apart_iff (A := {ℓ}))).trans ⟨fun apart => ?_, fun same => ?_⟩
  · have one {E : Chord} (hE : E ∈ T.arcs {ℓ}) (left : OnLeft E Z) : OnLeft E K := by_contra fun right =>
      apart E hE (by dsimp only; by_picture [(crossed.2 ⟨farey_of_mem_doors hℓ hE, right, left⟩).2])
    refine fun E hE => ⟨?_, one hE⟩
    have ne := (farey_of_mem_doors hℓ hE).ne
    simpa only [onLeft_swap ne hK.ne, onLeft_swap ne hZ.ne, not_imp_not] using one (swap_mem_arcs hE)
  · have one {E : Chord} (hE : E ∈ T.arcs {ℓ})
        (h : Ccw E.2 E.1 (farCorner K Z) ∧ Ccw E.1 E.2 (farCorner Z K)) : False :=
      have ⟨_, right, left⟩ := crossed.1 ⟨farey_of_mem_doors hℓ hE, h⟩
      right ((same E hE).2 left)
    rintro E hE (h | h) <;> dsimp only at h
    exacts [one (swap_mem_arcs hE) (by dsimp only [Prod.swap]; by_picture [h]), one hE (by by_picture [h])]

theorem sameRegion_of_notMem (hD : Farey D.1 D.2) (h : D ∉ T.arcs {ℓ}) : SameRegion (T.arcs {ℓ}) D D.swap :=
  (isArc_of_farey hℓ).lifted.sameRegion_swap hD.ne (fun hE => hD.not_linked (farey_of_mem_doors hℓ hE)) h

/-- The exit is `Z` itself, or the door of the room of `K` behind which `Z` lies. -/
theorem exit_spec (hK : Farey K.1 K.2) (hZ : Farey Z.1 Z.2) : T.IsStop ℓ (T.exit ℓ K Z) ∧
    SameRegion (T.arcs {ℓ}) K (T.exit ℓ K Z).1 ∧
    (T.exit ℓ K Z = (Z, false) ∨ (T.exit ℓ K Z).2 ∧ ¬ OnLeft (T.exit ℓ K Z).1 Z) := by
  unfold exit
  split
  next h => exact ⟨⟨hZ, nofun⟩, (sameRoom_iff hℓ hK hZ).1 h, .inl rfl⟩
  next h =>
    obtain ⟨hE, -, right, before, after⟩ := OfTriangles.isLostAt (g := T.SameRoom ℓ K)
      (fun x y z t h => (sameRoom_iff (Z := (y, z)) hℓ hK t.rotate.farey).2
        (((sameRoom_iff (Z := (x, y)) hℓ hK t.farey).1 h).trans (sameRegion_next hℓ t)))
      hK hZ ((sameRoom_iff hℓ hK hK).2 (.refl K)) h
    rw [sameRoom_iff hℓ hK hE] at before
    exact ⟨⟨hE, fun _ => by_contra fun no =>
      after ((sameRoom_iff (Z := (lostAt (T.SameRoom ℓ K) K Z).swap) hℓ hK hE.symm).2
        (before.trans (sameRegion_of_notMem hℓ hE no)))⟩, before,
      .inr ⟨rfl, right⟩⟩

theorem Leads.not_onLeft (h : T.Leads ℓ (D, true) Z) : ¬ OnLeft D Z :=
  (onLeft_swap (Normal.isStop h).farey.ne.symm (Normal.farey h).ne).1 (Normal.onLeft h hℓ rfl)

theorem Leads.exit_eq (h : T.Leads ℓ Y Z) (hY : T.IsStop ℓ Y) (hK : Farey K.1 K.2)
    (same : SameRegion (T.arcs {ℓ}) K Y.1) : T.exit ℓ K Z = Y := by
  obtain ⟨D, _ | _⟩ := Y
  · obtain rfl : D = Z := h
    exact ite_eq_left ((sameRoom_iff hℓ hK hY.farey).2 same)
  obtain ⟨stop, room, eq | ⟨door, right⟩⟩ := exit_spec (T := T) hℓ hK (Normal.farey h)
  · rw [eq] at room
    exact absurd (((same.symm.trans room) D (hY.door rfl)).1 (onLeft_self D)) (h.not_onLeft hℓ)
  · exact Prod.ext ((isArc_of_farey hℓ).eq_of_not_onLeft (stop.door door) (hY.door rfl) (room.symm.trans same)
      (Normal.farey h).ne right (h.not_onLeft hℓ)) door

/-- The next stop of a normal path can be computed from any triangle of the room. -/
theorem Normal.exit (h : T.Normal ℓ X Z) (hK : Farey K.1 K.2) (same : SameRegion (T.arcs {ℓ}) K X.1) :
    T.Settled ℓ X (T.exit ℓ K Z) ∧ T.Leads ℓ (T.exit ℓ K Z) Z := by
  obtain ⟨Y, settled, leads⟩ := h.exists_leads
  rw [leads.exit_eq hℓ settled.right hK (same.trans settled.same)]
  exact ⟨settled, leads⟩

/-- Two normal paths from one triangle run together until they have entered the room of the median. -/
private theorem exists_common_stop (hA : T.Normal ℓ (M, false) A) (hZ : T.Normal ℓ (M, false) Z)
    (median : IsMedianTriangle M A Z K) :
    ∃ W : Stop, SameRegion (T.arcs {ℓ}) K W.1 ∧ T.Normal ℓ W A ∧ T.Normal ℓ W Z := by
  have hM : Farey M.1 M.2 := hA.isStop.farey
  obtain ⟨hK, most⟩ := median
  obtain ⟨stop, room, eq | ⟨door, right⟩⟩ := exit_spec (T := T) hℓ hK hM
  · exact ⟨_, eq ▸ room, hA, hZ⟩
  have both := most _ stop.farey ((room _ (stop.door door)).2 (onLeft_self _))
  have through {Z : Chord} (h : T.Normal ℓ (M, false) Z) (left : OnLeft (T.exit ℓ K M).1 Z) :=
    h.through hℓ (swap_mem_arcs (stop.door door)) ((onLeft_swap stop.farey.ne hM.ne).2 right)
      fun k => (onLeft_swap stop.farey.ne h.farey.ne).1 k left
  exact ⟨(_, true), room, through hA (both.1.resolve_left right), through hZ (both.2.1.resolve_left right)⟩

variable [T.IsClosed]

/-- Two stops of a room lie in one wall, or form a passage and are different. -/
private theorem passage_or (hX : T.IsStop ℓ X) (hY : T.IsStop ℓ Y) (same : SameRegion (T.arcs {ℓ}) X.1 Y.1) :
    (∃ j : ℤ, X.move (T.stride X ^ j) = Y) ∨ T.Passage ℓ X Y ∧ X ≠ Y := by
  refine or_iff_not_imp_left.2 fun no =>
    ⟨⟨hX, hY, same, fun ⟨a, b, eq⟩ => no ?_⟩, fun eq => no ⟨0, by simpa [Stop.move]⟩⟩
  obtain ⟨j, eq⟩ := (isArc_of_farey hℓ).exists_along_zpow (hX.door a) (hY.door b) eq.symm
  exact ⟨j, Prod.ext (by simp only [stride, ite_eq_left a, eq]) (a.trans b.symm)⟩

/-- A wall has only one foot. -/
private theorem Settled.eq_zero {i j : ℤ} (h : T.Settled ℓ (D, true) Y) (side : T.SameArc ℓ D)
    (h' : T.Settled ℓ (T.along D ^ i • D, true) (Y.move (T.stride Y ^ j))) : i = 0 :=
  (((h.settled_iff hℓ i j).1 h').1 ⟨rfl, side⟩).trans h.shift_left

/-- So normal paths that enter a room at different feet in one wall leave it by different walls. -/
private theorem passage_of_feet {E : Chord} {k : ℤ} (hA : T.Normal ℓ (E, true) A)
    (hZ : T.Normal ℓ (T.along E ^ k • E, true) Z) (side : T.SameArc ℓ E) (ne : k ≠ 0) :
    T.Passage ℓ (T.exit ℓ E A) (T.exit ℓ E Z) ∧ T.Leads ℓ (T.exit ℓ E A) A ∧ T.Leads ℓ (T.exit ℓ E Z) Z ∧
      T.exit ℓ E A ≠ T.exit ℓ E Z := by
  have arc := T.isArc_of_farey hℓ
  obtain ⟨sX, lX⟩ := hA.exit hℓ (K := E) hA.isStop.farey (.refl E)
  obtain ⟨sY, lY⟩ := hZ.exit hℓ (K := E) hA.isStop.farey (arc.sameRegion_along (hA.isStop.door rfl) k)
  obtain ⟨j, eq⟩ | ⟨passage, differ⟩ := passage_or hℓ sX.right sY.right
    (sX.same.symm.trans ((arc.sameRegion_along (hA.isStop.door rfl) k).trans sY.same))
  · exact absurd (sX.eq_zero hℓ side (eq.symm ▸ sY)) ne
  · exact ⟨passage, lX, lY, differ⟩

/-- After `Z` has moved by a contractible loop, the two paths leave the room of `K` by different walls, or end there. -/
theorem parting_spec (hA : T.Normal ℓ (M, false) A) (hZ : T.Normal ℓ (M, false) Z) :
    ∃ K, ∃ ν ∈ T.contractible, T.parting ℓ M A Z = (K, ν • Z) ∧ T.Passage ℓ (T.exit ℓ K A) (T.exit ℓ K (ν • Z)) ∧
      T.Leads ℓ (T.exit ℓ K A) A ∧ T.Leads ℓ (T.exit ℓ K (ν • Z)) (ν • Z) ∧
      (T.exit ℓ K A = T.exit ℓ K (ν • Z) → A = Z) := by
  have arc := T.isArc_of_farey hℓ
  have hM : Farey M.1 M.2 := hA.isStop.farey
  obtain ⟨hK, most⟩ := isMedianTriangle hM hA.farey hZ.farey.ne
  dsimp only [parting]
  generalize medianTriangle M A Z = K at *
  obtain ⟨W, room, hA, hZ⟩ := exists_common_stop hℓ hA hZ ⟨hK, most⟩
  obtain ⟨sX, lX⟩ := hA.exit hℓ hK room
  obtain ⟨sY, lY⟩ := hZ.exit hℓ hK room
  by_cases pinch : T.Pinch (T.exit ℓ K A) (T.exit ℓ K Z)
  swap
  · refine ⟨K, 1, one_mem _, ?_⟩
    rw [one_smul]
    refine ⟨ite_eq_right pinch, ⟨sX.right, sY.right, sX.same.symm.trans sY.same, pinch⟩, lX, lY, fun eq => ?_⟩
    rw [eq] at pinch lX
    rw [Leads, ite_eq_right fun door => pinch ⟨door, door, rfl⟩] at lX lY
    exact lX.symm.trans lY
  -- The paths leave by two doors of one wall, which are `k` steps apart.
  rw [ite_eq_left pinch]
  generalize T.exit ℓ K A = X, T.exit ℓ K Z = Y at *
  obtain ⟨⟨E, _⟩, D, _⟩ := X, Y
  obtain ⟨rfl, rfl, eq⟩ := pinch
  have hD : D ∈ T.arcs {ℓ} := sY.right.door rfl
  have edge : Farey D.1 D.2 := sY.right.farey
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, E = T.along D ^ k • D := arc.exists_along_zpow hD (sX.right.door rfl) eq
  have ne : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero, one_smul] at lX
    exact (most D edge (((room.trans sY.same) D hD).2 (onLeft_self D))).2.2.elim (lX.not_onLeft hℓ) (lY.not_onLeft hℓ)
  -- The doors were not chosen in this room, so they were chosen in the next.
  have side : T.SameArc ℓ D.swap := (sameArc_swap_of_mem_doors hℓ hD).2 fun side =>
    ne (sY.symm.eq_zero hℓ (j := 0) side (by simpa only [Stop.move, zpow_zero, one_smul] using sX.symm))
  have mem := sY.right.detour_mem k
  have power := sY.right.isArc.along_zpow_mem k
  refine ⟨_, _, mem, by rw [foot_of_eq edge (k := k) rfl], ?_⟩
  have hZ := Normal.move lY (contractible_le_deck mem)
  generalize hE : (T.along D ^ k • D).swap = E
  replace hA : T.Normal ℓ (E, true) A := hE ▸ lX
  replace hE : T.along D ^ k • D.swap = E := hE
  have moved : T.detour (D, true) k • D.swap = T.along E ^ k • E := by
    rw [detour_door sY.right.isArc, ← hE, sY.right.isArc.swap.along_smul power, conj_zpow, smul_smul,
      inv_mul_cancel_right]
  simp only [Stop.move, moved] at hZ
  obtain ⟨passage, lX, lY, differ⟩ := passage_of_feet hℓ hA hZ (hE ▸ side.trans (sameArc_smul power _)) ne
  exact ⟨passage, lX, lY, fun eq => absurd eq differ⟩

/-- The result is normal, and is homotopic to the path from `A` to `Z`. -/
theorem joinPaths_spec (hA : T.Normal ℓ (M, false) A) (hZ : T.Normal ℓ (M, false) Z) :
    T.Normal ℓ (A, false) (T.joinPaths ℓ M A Z) ∧ ∃ ν ∈ T.contractible, ν • Z = T.joinPaths ℓ M A Z := by
  obtain ⟨K, ν, mem, eq, passage, lX, lY, -⟩ := parting_spec hℓ hA hZ
  simp only [joinPaths, eq]
  have back := inv_mem (passage.left.detour_mem (T.shift ℓ (T.exit ℓ K A) (T.exit ℓ K (ν • Z))))
  exact ⟨by simpa only [Stop.move, inv_smul_smul] using (passage.normal hℓ lX lY).move (contractible_le_deck back),
    _, mul_mem back (mul_mem (passage.right.detour_mem _) mem), by rw [mul_smul, mul_smul]⟩

/-- **The normal form is unique.** Two normal paths that are homotopic on the closed surface are equal. -/
theorem Normal.unique (hA : T.Normal ℓ (M, false) A) (hZ : T.Normal ℓ (M, false) (ν • A)) (hν : ν ∈ T.contractible) :
    A = ν • A := by
  obtain ⟨K, μ, mem, -, passage, lX, lY, same⟩ := parting_spec hℓ hA hZ
  have arc := T.isArc_of_farey hℓ
  have meet := arc.anchor_smul_of_contractible hA.farey.ne (mul_mem mem hν)
  rw [mul_smul] at meet
  have endX := fun door => passage.anchor_ne hℓ door lX lY meet.symm
  have endY := fun door => passage.symm.anchor_ne hℓ door lY lX meet
  rw [Leads, ite_eq_right endX] at lX
  rw [Leads, ite_eq_right endY] at lY
  have room := passage.same
  rw [lX, lY, smul_smul] at room
  refine same (Prod.ext ?_ ((Bool.eq_false_iff.2 endX).trans (Bool.eq_false_iff.2 endY).symm))
  rw [lX, lY, smul_smul, arc.eq_one_of_sameRoom (mul_mem mem hν) hA.farey.ne room, one_smul]

theorem Normal.straighten_eq (h : T.Normal ℓ (A, false) Z') (hν : ν ∈ T.contractible) (eq : ν • Z = Z') :
    T.straighten ℓ A Z = Z' := by
  obtain ⟨normal, μ, hμ, eq'⟩ :
      T.Normal ℓ (A, false) (T.straighten ℓ A Z) ∧ ∃ ν ∈ T.contractible, ν • Z = T.straighten ℓ A Z :=
    Classical.epsilon_spec (p := fun Z' => T.Normal ℓ (A, false) Z' ∧ ∃ ν ∈ T.contractible, ν • Z = Z')
      ⟨Z', h, ν, hν, eq⟩
  rw [← eq', eq_inv_smul_iff.2 eq, smul_smul] at normal ⊢
  exact (h.unique hℓ normal (mul_mem hμ (inv_mem hν))).symm

end Triangulation

end MappingClasses
