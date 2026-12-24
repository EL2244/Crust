import MappingClasses.Closed.Pieces.Existence
import MappingClasses.Closed.Pieces.Restrict

/-!
# The regions between disjoint walls form a tree

We use two properties of a tree. It is connected, so that one can argue by induction from region to region. And it has
no cycles, so that a function on the regions can be made to jump across the walls in any way we like. The reason is that
a path without backtracking crosses a nested sequence of walls.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {T : Triangulation} [T.IsClosed] {W B : Set T.Circle} {u v w x : T.Circle}

/-- One can pass from any wall to any other by crossing regions and walls. -/
theorem Triangulation.IsWallSystem.region_induction (hW : T.IsWallSystem W) {P : T.Circle → Prop}
    (inside : ∀ B, BoundsRegion W B → ∀ v ∈ B, ∀ w ∈ B, P v → P w) (across : ∀ w, P w → P w.rev) (hv : v ∈ W)
    (hw : w ∈ W) (start : P v) : P w := by
  obtain ⟨_, _, _, _, _, _, C, -⟩ := hW.exists_closedCut hv
  exact C.wall_induction (fun b hb i p q => inside _
    ((C.boundsRegion i).image (preservesOrder_of_mem_mod (pi_le_mod hb)) (Circle.rev_apply (pi_le_mod hb))
      (hW.apply_mem_iff ⟨b, hb⟩)) _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩) (fun w _ => across w) hv hw start

/-- The two walls have the same region on their right. -/
private def Neighbours (W : Set T.Circle) (v w : T.Circle) : Prop := v = w ∨ ∃ B, BoundsRegion W B ∧ v ∈ B ∧ w ∈ B

omit [T.IsClosed] in
private theorem Neighbours.symm (h : Neighbours W v w) : Neighbours W w v :=
  h.imp Eq.symm fun ⟨B, hB, hv, hw⟩ => ⟨B, hB, hw, hv⟩

omit [T.IsClosed] in
private theorem Neighbours.trans : Neighbours W u v → Neighbours W v w → Neighbours W u w
  | .inl eq, h => eq ▸ h
  | h, .inl eq => eq ▸ h
  | .inr ⟨_, hB, hu, hv⟩, .inr ⟨B', hB', hv', hw⟩ => .inr ⟨B', hB', hB.subset_of_mem hB' hv hv' hu, hw⟩

private theorem Neighbours.nested (h : Neighbours W v.rev w) (ne : v.rev ≠ w) : v.Nested w := by
  obtain ⟨B, hB, hv, hw⟩ := h.resolve_left ne
  simpa only [Circle.Nested, Circle.rev_rev] using hB.facing _ hv w hw ne

variable {H : Type} [Group H] {jump : T.Circle → H} {h k : H}

/-- A path without backtracking that sets out from the wall `x` is about to cross the wall `w`, and its jumps so far
amount to `h`. -/
private inductive Reaches (W : Set T.Circle) (jump : T.Circle → H) (x : T.Circle) : T.Circle → H → Prop
  | left : Reaches W jump x x 1
  | right : Reaches W jump x x.rev (jump x)
  | step {v w : T.Circle} {h : H} :
    Reaches W jump x v h → Neighbours W v.rev w → v.rev ≠ w → Reaches W jump x w (h * jump v)

private theorem Reaches.nested (reaches : Reaches W jump x w h) : ∃ u, (u = x ∨ u = x.rev) ∧ (u = w ∨ u.Nested w) := by
  induction reaches with
  | left => exact ⟨_, .inl rfl, .inl rfl⟩
  | right => exact ⟨_, .inr rfl, .inl rfl⟩
  | step _ same ne ih =>
    exact ih.imp fun _ => .imp_right fun h => .inr (h.elim (· ▸ same.nested ne) (·.trans (same.nested ne)))

/-- Two such paths never head towards each other. -/
private theorem Reaches.not_nested (first : Reaches W jump x v h) (second : Reaches W jump x w k) :
    ¬ v.Nested w.rev := fun towards => by
  obtain ⟨a, ha, av⟩ := first.nested
  obtain ⟨b, hb, bw⟩ := second.nested
  have aw : a.Nested w.rev := av.elim (· ▸ towards) (·.trans towards)
  have ab : a.Nested b.rev := bw.elim (· ▸ aw) fun bw =>
    aw.trans (by simp only [Circle.Nested, Circle.rev_rev]; by_picture [bw])
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb, Circle.Nested, Circle.rev_rev] at ab <;>
    by_picture [ab]

/-- So they can enter a region through only one of its walls. -/
private theorem Reaches.eq (first : Reaches W jump x v h) (second : Reaches W jump x w k)
    (same : Neighbours W v.rev w.rev) : v = w :=
  Circle.rev_inj.1 (not_not.1 fun ne => first.not_nested second (same.nested ne))

private theorem Reaches.unique (first : Reaches W jump x v h) (second : Reaches W jump x w k) (eq : v = w) : h = k := by
  have beyond {v w h} (reaches : Reaches W jump x v h) (nested : v.Nested w) : w ≠ x ∧ w ≠ x.rev :=
    ⟨fun eq => reaches.not_nested .right (by rwa [Circle.rev_rev, ← eq]),
      fun eq => reaches.not_nested .left (eq ▸ nested)⟩
  induction first generalizing w k with
  | left =>
    obtain _ | _ | ⟨reaches, same, ne⟩ := second
    exacts [rfl, absurd eq.symm x.rev_ne, absurd eq.symm (beyond reaches (same.nested ne)).1]
  | right =>
    obtain _ | _ | ⟨reaches, same, ne⟩ := second
    exacts [absurd eq x.rev_ne, rfl, absurd eq.symm (beyond reaches (same.nested ne)).2]
  | step reaches same ne ih =>
    obtain _ | _ | ⟨reaches', same', -⟩ := second
    · exact absurd eq (beyond reaches (same.nested ne)).1
    · exact absurd eq (beyond reaches (same.nested ne)).2
    obtain rfl := reaches.eq reaches' (same.trans (eq ▸ same'.symm))
    rw [ih reaches' rfl]

/-- There is a function on the regions that has prescribed jumps across the walls. -/
theorem Triangulation.IsWallSystem.exists_jumping (hW : T.IsWallSystem W) (hx : x ∈ W) (jump : T.Circle → H)
    (back : ∀ w, jump w.rev = (jump w)⁻¹) : ∃ U : T.Circle → H,
      (∀ B, BoundsRegion W B → ∀ v ∈ B, ∀ w ∈ B, U v = U w) ∧ ∀ w ∈ W, U w.rev = U w * jump w := by
  let Value (w : T.Circle) (h : H) := ∃ v k, Reaches W jump x v k ∧ Neighbours W v.rev w ∧ h = k * jump v
  have before {w h} (reaches : Reaches W jump x w h) : Value w h := by
    obtain _ | _ | ⟨reaches, same, -⟩ := reaches
    exacts [⟨_, _, .right, .inl x.rev_rev, by simp [back]⟩, ⟨_, _, .left, .inl rfl, by simp⟩,
      ⟨_, _, reaches, same, rfl⟩]
  have inside {v w h} (same : Neighbours W v w) : Value v h → Value w h :=
    fun ⟨u, k, reaches, near, eq⟩ => ⟨u, k, reaches, near.trans same, eq⟩
  have across {w h} : Value w h → Value w.rev (h * jump w) := by
    rintro ⟨v, k, reaches, same, rfl⟩
    obtain rfl | ne := eq_or_ne v.rev w
    · simpa only [Circle.rev_rev, back, mul_inv_cancel_right] using before reaches
    · exact ⟨w, _, reaches.step same ne, .inl rfl, rfl⟩
  have unique {w h k} : Value w h → Value w k → h = k := by
    rintro ⟨v, _, first, same, rfl⟩ ⟨_, _, second, same', rfl⟩
    obtain rfl := first.eq second (same.trans same'.symm)
    rw [first.unique second rfl]
  have value {w} (hw : w ∈ W) : Value w (Classical.epsilon (Value w)) := Classical.epsilon_spec <|
    hW.region_induction (P := fun w => ∃ h, Value w h)
      (fun B hB _ hv _ hw => .imp fun _ => inside (.inr ⟨B, hB, hv, hw⟩))
      (fun _ ⟨_, h⟩ => ⟨_, across h⟩) hx hw ⟨_, before .left⟩
  exact ⟨fun w => Classical.epsilon (Value w),
    fun B hB v hv w hw => unique (inside (.inr ⟨B, hB, hv, hw⟩) (value (hB.subset hv))) (value (hB.subset hw)),
    fun w hw => unique (value (hW.rev_mem w hw)) (across (value hw))⟩

end MappingClasses
