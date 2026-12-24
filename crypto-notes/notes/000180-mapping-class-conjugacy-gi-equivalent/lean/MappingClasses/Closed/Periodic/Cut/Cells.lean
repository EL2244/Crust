import MappingClasses.Closed.Periodic.Small
import MappingClasses.Closed.Pieces.Restrict
import MappingClasses.Circle.Rotation

/-!
# Where the centre of a rotation lies

A system of disjoint walls divides the plane into *cells*, which are the regions between the walls and the walls
themselves. We describe a cell by the walls that bound it. A rotation preserves exactly one cell. Unless it reverses a
wall, this is the region that is bounded by the walls nearest to its centre, in the sense of `Small`.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} {W B B' : Set T.Circle} {g ψ : Perm T.Circle} {v w : T.Circle} {n : ℕ}

/-- The walls in `B` bound a cell, and have it on their right. -/
structure BoundsCell (W B : Set T.Circle) : Prop where
  subset : B ⊆ W
  facing : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → w = v.rev ∨ v.rev.Nested w
  hides : ∀ w ∈ W, ∃ v ∈ B, v.Hides w

variable [T.IsClosed]

theorem boundsCell_of_boundsRegion (h : BoundsRegion W B) : BoundsCell W B :=
  ⟨h.subset, fun v hv w hw ne => .inr (by simpa only [Circle.Nested, Circle.rev_rev] using h.facing v hv w hw ne),
    h.hides⟩

theorem boundsCell_pair (hW : T.IsWallSystem W) (hv : v ∈ W) : BoundsCell W {v, v.rev} where
  subset := Set.insert_subset hv (Set.singleton_subset_iff.2 (hW.rev_mem v hv))
  facing := by rintro _ (rfl | rfl) _ (rfl | rfl) ne <;> simp_all
  hides w hw := by
    have : v.Hides w ∨ v.rev.Hides w := by by_picture [back v, hW.not_transverse v hv w hw]
    simpa using this

theorem BoundsCell.image (h : BoundsCell W B) (hg : g ∈ T.mod) (invariant : ∀ x, g x ∈ W ↔ x ∈ W) :
    BoundsCell W (g '' B) where
  subset := Set.image_subset_iff.2 fun x hx => (invariant x).2 (h.subset hx)
  facing := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ ne
    simpa [Circle.rev_apply hg, Circle.nested_apply_iff hg] using h.facing v hv w hw (mt (congrArg g) ne)
  hides := g.surjective.forall.2 fun w hw =>
    let ⟨v, hv, hides⟩ := h.hides w ((invariant w).1 hw)
    ⟨_, ⟨v, hv, rfl⟩, by simpa only [Circle.Hides, Circle.rev_apply hg, ccw_map hg] using hides⟩

/-- A lift without fixed points preserves at most one cell. -/
theorem BoundsCell.subset_of_mapsTo (h : BoundsCell W B) (h' : BoundsCell W B') (hψ : ψ ∈ T.mod) (moves : ∀ x, x ≠ ψ x)
    (keeps : Set.MapsTo ψ B B) (keeps' : Set.MapsTo ψ B' B') : B ⊆ B' := by
  have above {B B' : Set T.Circle} (h : BoundsCell W B) (h' : BoundsCell W B') (keeps : Set.MapsTo ψ B B)
      (keeps' : Set.MapsTo ψ B' B') {w} (hw : w ∈ B) : ∃ v ∈ B', w = v ∨ v.Nested w := by
    obtain ⟨v, hv, hides⟩ := h'.hides w (h.subset hw)
    have far : ¬ Ccw v (ψ w) v.rev ∧ ¬ Ccw v (ψ w).rev v.rev := by
      have hides : (ψ v).Hides (ψ w) := by simpa only [Circle.Hides, Circle.rev_apply hψ, ccw_map hψ] using hides
      by_picture [back v, h'.facing v hv _ (keeps' hv) (moves v), ends (ψ v) v, hides]
    obtain inside | ⟨rfl, eq⟩ : (w = v ∨ v.Nested w) ∨ w = v.rev ∧ ψ w = v := by
      by_picture [back w, v.rev_ne, ends v w, ends w v, hides, h.facing w hw _ (keeps hw) (moves w), far]
    · exact ⟨v, hv, inside⟩
    · exact ⟨_, keeps' hv, .inl (Circle.rev_eq_iff.2 (by rw [Circle.rev_apply hψ, eq]))⟩
  intro w hw
  obtain ⟨v, hv, first⟩ := above h h' keeps keeps' hw
  obtain ⟨u, hu, second⟩ := above h' h keeps' keeps hv
  rwa [show w = v by by_picture [back u, ends u w, ends u v, h.facing u hu w hw, first, second]]

theorem apply_ne_of_isRotation (r : IsRotation ψ n) (hψ : ψ ∈ T.mod) (x : T.Circle) : x ≠ ψ x := fun fixed =>
  r.ne_one ((preservesOrder_of_mem_mod hψ).eq_one_of_apply_eq (Nat.zero_lt_of_lt r.two_le) r.pow_eq_one fixed.symm)

/-- A rotation reverses a wall, or preserves the region on the right of a wall. -/
theorem reverses_or_nearest (r : IsRotation ψ n) (hψ : ψ ∈ T.mod) (hW : T.IsWallSystem W) (few : FewCurves W)
    (invariant : ∀ x, ψ x ∈ W ↔ x ∈ W) (hw : w ∈ W) :
    ∃ v ∈ W, ψ v = v.rev ∨ ∀ B, BoundsRegion W B → v ∈ B → Set.MapsTo ψ B B := by
  by_cases reverses : ∃ v ∈ W, ψ v = v.rev
  · exact reverses.imp fun _ => .imp_right .inl
  have flat := not_nested_apply hψ (Nat.zero_lt_of_lt r.two_le) r.pow_eq_one
  have S : Surrounds W ψ := ⟨few, hψ, invariant, fun x hx => (small_or hψ x).resolve_right <| by
    simp only [not_or]
    exact ⟨hW.not_transverse x hx _ ((invariant x).2 hx), fun eq => reverses ⟨x, hx, eq⟩,
      (apply_ne_of_isRotation r hψ x).symm, flat _, flat _⟩⟩
  obtain ⟨v, near⟩ : ∃ v, Nearest W ψ v := (S.small w hw).elim
    (fun h => (h.exists_nearest hψ few hw).imp fun _ => And.left)
    fun h => (h.exists_nearest hψ few (hW.rev_mem w hw)).imp fun _ => And.left
  refine ⟨v, near.mem, .inr fun B h hv => ?_⟩
  have image : ψ v ∈ B := by
    obtain ⟨u, hu, hides⟩ := h.hides _ (S.nearest_apply near).mem
    have ne : v ≠ u := by rintro rfl; by_picture [back v, near.small, hides]
    have facing : v.rev.Nested u := by simpa only [Circle.Nested, Circle.rev_rev] using h.facing v hv u hu ne
    have maximal := fun nested => (S.nearest_apply near).maximal u (h.subset hu) nested
      (S.small_of_misses near (h.subset hu) facing)
    rwa [show ψ v = u by by_picture [back v, facing, near.small, hides, ends u (ψ v), maximal]]
  exact fun x hx => (h.image (preservesOrder_of_mem_mod hψ) (Circle.rev_apply hψ) invariant).subset_of_mem h
    ⟨v, hv, rfl⟩ image ⟨x, hx, rfl⟩

end Lines

end MappingClasses
