import MappingClasses.Closed.Words.Passages

/-!
# Normal paths

A path on the closed surface that misses the puncture lifts to the Farey plane, where we give it by its first and last
triangles. Moving the last triangle by a contractible loop gives a homotopic path. Among these homotopic paths we look
for a *normal* one, whose passages through rooms are all settled. This is Britton's normal form for the splitting of the
fundamental group along the curve of the edge `ℓ`. Here we show how a door slides along its wall, and that a normal path
crosses no wall twice.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable (T : Triangulation) (ℓ : Chord)

/-- The path that enters a room at `W` and ends in the triangle `Z` is normal. -/
inductive Normal : Stop → Chord → Prop
  | stop {W Z} : T.Settled ℓ W (Z, false) → Normal W Z
  | cross {W D Z} : T.Settled ℓ W (D, true) → Normal (Prod.swap D, true) Z → Normal W Z

/-- A normal path leaves its room at `Y` and ends in the triangle `Z`. -/
def Leads (Y : Stop) (Z : Chord) : Prop := if Y.2 then T.Normal ℓ (Y.1.swap, true) Z else Y.1 = Z

/-- The contractible loop by which the rest of a path moves when its door moves `k` steps along the wall. -/
def detour (Y : Stop) (k : ℤ) : Perm Cusp := modularPow (T.stride Y) k * modularPow (T.stride (Y.1.swap, Y.2)) k

variable {T ℓ} {A D Z : Chord} {W X Y : Stop} {γ : Perm Cusp}

theorem Settled.normal (h : T.Settled ℓ W Y) (leads : T.Leads ℓ Y Z) : T.Normal ℓ W Z := by
  obtain ⟨D, _ | _⟩ := Y
  exacts [.stop ((show D = Z from leads) ▸ h), .cross h leads]

theorem Normal.exists_leads (h : T.Normal ℓ W Z) : ∃ Y, T.Settled ℓ W Y ∧ T.Leads ℓ Y Z := by
  obtain h | ⟨h, rest⟩ := h
  exacts [⟨_, h, rfl⟩, ⟨_, h, rest⟩]

theorem Normal.isStop (h : T.Normal ℓ W Z) : T.IsStop ℓ W := h.exists_leads.elim fun _ h => h.1.left

theorem Normal.farey (h : T.Normal ℓ W Z) : Farey Z.1 Z.2 := by
  induction h with
  | stop h => exact h.right.farey
  | cross _ _ ih => exact ih

/-- A normal path can be walked backwards, and then continued. -/
theorem Normal.reverse (h : T.Normal ℓ W A) (leads : T.Leads ℓ W Z) : T.Normal ℓ (A, false) Z := by
  induction h with
  | stop h => exact h.symm.normal leads
  | cross h _ ih => exact ih (h.symm.normal leads)

theorem Normal.symm (h : T.Normal ℓ (A, false) Z) : T.Normal ℓ (Z, false) A := h.reverse rfl

/-- A normal path does not come back through the door by which it entered. -/
theorem Normal.onLeft (h : T.Normal ℓ W Z) (hℓ : Farey ℓ.1 ℓ.2) (door : W.2) : OnLeft W.1 Z := by
  induction h with
  | stop h => exact (h.same _ (h.left.door door)).1 (onLeft_self _)
  | cross h rest ih =>
    exact by_contra fun back =>
      h.not_pinch ⟨door, rfl, congrArg _ ((isArc_of_farey hℓ).eq_of_not_onLeft (h.left.door door)
      (h.right.door rfl) h.same rest.farey.ne back ((onLeft_swap h.right.farey.ne rest.farey.ne).1 (ih rfl)))⟩

/-- It passes through every door between its ends. -/
theorem Normal.through (h : T.Normal ℓ W Z) (hℓ : Farey ℓ.1 ℓ.2) (hD : D ∈ T.arcs {ℓ}) (left : OnLeft D W.1)
    (right : ¬ OnLeft D Z) : T.Normal ℓ (D.swap, true) Z := by
  induction h with
  | stop h => exact absurd ((h.same D hD).1 left) right
  | @cross _ E _ h rest ih =>
    by_cases eq : D = E
    · rwa [eq]
    refine ih ?_ right
    have := (h.same D hD).1 left
    dsimp only [OnLeft, Prod.swap] at this ⊢
    by_picture [this, Prod.ext_iff.not.1 eq, (farey_of_mem_doors hℓ hD).not_linked h.right.farey]

variable [T.IsClosed]

theorem Normal.move (h : T.Normal ℓ W Z) (hγ : γ ∈ T.deck) : T.Normal ℓ (W.move γ) (γ • Z) := by
  induction h with
  | stop h => exact .stop (h.move hγ)
  | cross h _ ih => exact .cross (h.move hγ) ih

theorem detour_door (hD : T.IsArc D) (k : ℤ) : T.detour (D, true) k = T.along D ^ k * T.along D.swap ^ k := by
  simp only [detour, stride_door, modularPow_eq (deck_le_modular hD.isCurve_along.mem),
    modularPow_eq (deck_le_modular hD.swap.isCurve_along.mem)]

omit [T.IsClosed] in
theorem detour_end (k : ℤ) : T.detour (D, false) k = 1 := by simp [detour, modularPow_eq (one_mem _)]

theorem IsStop.detour_mem (h : T.IsStop ℓ Y) (k : ℤ) : T.detour Y k ∈ T.contractible := by
  obtain ⟨D, _ | _⟩ := Y
  · exact detour_end (T := T) k ▸ one_mem _
  have arc : T.IsArc D := h.isArc
  rw [detour_door arc, ← push_eq_one_iff (mul_mem (arc.along_zpow_mem k) (arc.swap.along_zpow_mem k)),
    push_mul (arc.along_zpow_mem k) (arc.swap.along_zpow_mem k), push_zpow arc.isCurve_along.mem,
    push_zpow arc.swap.isCurve_along.mem, arc.push_along, arc.swap.push_along, arc.wall_swap, Circle.push_rev, inv_inv,
    inv_zpow, inv_mul_cancel]

/-- A door can slide along its wall, taking the rest of the path with it, unless the room behind it has chosen it. -/
theorem Leads.slide (h : T.Leads ℓ Y Z) (hℓ : Farey ℓ.1 ℓ.2) (hY : T.IsStop ℓ Y) {k : ℤ}
    (free : ¬ T.SameArc ℓ Y.1 → k = 0) : T.Leads ℓ (Y.move (T.stride Y ^ k)) (T.detour Y k • Z) := by
  obtain ⟨D, _ | _⟩ := Y
  · simpa [detour_end, Stop.move] using h
  obtain ⟨X, settled, leads⟩ := Normal.exists_leads h
  have moved := (settled.settled_iff hℓ (-k) 0).2
    ⟨fun side => by rw [free ((sameArc_swap_of_mem_doors hℓ (hY.door rfl)).1 side.2), settled.shift_left]; rfl,
      fun _ => settled.shift_right.symm⟩
  simp only [Stop.move, zpow_zero, one_smul] at moved
  have := (moved.normal leads).move (contractible_le_deck (hY.detour_mem k))
  rw [detour_door hY.isArc] at this ⊢
  simp only [Stop.move, stride_door, smul_smul, zpow_neg, mul_inv_cancel_right] at this
  exact this

/-- Two normal paths that leave a room by different walls join to a normal path, once their doors have moved. -/
theorem Passage.normal (h : T.Passage ℓ X Y) (hℓ : Farey ℓ.1 ℓ.2) (hA : T.Leads ℓ X A) (hZ : T.Leads ℓ Y Z) :
    T.Normal ℓ (T.detour X (T.shift ℓ X Y) • A, false) (T.detour Y (T.shift ℓ Y X) • Z) :=
  (((h.settled_iff hℓ _ _).2 ⟨fun _ => rfl, fun _ => rfl⟩).symm.normal
    (hA.slide hℓ h.left fun free => ite_eq_right fun k => free k.2)).reverse
    (hZ.slide hℓ h.right fun free => ite_eq_right fun k => free k.2)

/-! ## Britton's lemma -/

private theorem Passage.faces_of (h : T.Passage ℓ X Y) (hℓ : Farey ℓ.1 ℓ.2) (door : X.2)
    (onward : if Y.2 then (T.wall Y.1.swap).Faces (T.anchor ℓ Z) else Y.1 = Z) : (T.wall X.1).Faces (T.anchor ℓ Z) := by
  have arc := T.isArc_of_farey hℓ
  have hX := h.left.door door
  split at onward
  next door' =>
    have facing := (arc.adjacent_of_along_ne hX (h.right.door door') h.same fun eq => h.not_pinch ⟨door, door', eq⟩).2.1
    rw [h.right.isArc.wall_swap, Circle.faces_rev] at onward
    by_picture [facing, onward]
  next =>
    exact onward ▸ arc.faces_anchor (arc.wall_mem_walls_point hX) h.left.farey.ne h.right.farey.ne h.same
      (.inl (arc.anchor_door hX))

/-- A normal path does not come back through the wall by which it entered. -/
theorem Normal.faces (h : T.Normal ℓ W Z) (hℓ : Farey ℓ.1 ℓ.2) (door : W.2) : (T.wall W.1).Faces (T.anchor ℓ Z) := by
  induction h with
  | stop h => exact h.faces_of hℓ door rfl
  | cross h _ ih => exact h.faces_of hℓ door (ih rfl)

/-- The wall of any door on a normal path separates its ends. -/
theorem Normal.separates (h : T.Normal ℓ (A, false) Z) (hℓ : Farey ℓ.1 ℓ.2) (hD : D ∈ T.arcs {ℓ}) (left : OnLeft D A)
    (right : ¬ OnLeft D Z) : (T.wall D).Faces (T.anchor ℓ A) ∧ ¬ (T.wall D).Faces (T.anchor ℓ Z) := by
  have edge := farey_of_mem_doors hℓ hD
  refine ⟨(h.symm.through hℓ (swap_mem_arcs hD) ((onLeft_swap edge.ne h.farey.ne).2 right)
    fun k => (onLeft_swap edge.ne h.symm.farey.ne).1 k left).faces hℓ rfl, ?_⟩
  rw [← Circle.faces_rev, ← (isArc_of_farey edge).wall_swap]
  exact (h.through hℓ hD left right).faces hℓ rfl

/-- Two normal paths that leave a room by different walls do not meet again. -/
theorem Passage.anchor_ne (h : T.Passage ℓ X Y) (hℓ : Farey ℓ.1 ℓ.2) (door : X.2) (hA : T.Leads ℓ X A)
    (hZ : T.Leads ℓ Y Z) : T.anchor ℓ A ≠ T.anchor ℓ Z := fun eq => by
  rw [Leads, ite_eq_left door] at hA
  have behind : (T.wall X.1.swap).Faces (T.anchor ℓ A) := hA.faces hℓ rfl
  rw [h.left.isArc.wall_swap, Circle.faces_rev, eq] at behind
  refine behind (h.faces_of hℓ door ?_)
  unfold Leads at hZ
  split at hZ
  next door => rw [ite_eq_left door]; exact Normal.faces (W := (Y.1.swap, true)) hZ hℓ rfl
  next door => rwa [ite_eq_right door]

end Triangulation

end MappingClasses
