import MappingClasses.Closed.Periodic.Sliding

/-!
# The walls around a centre

We have a circle at infinity, but no plane on which the lifts act. Still the circle tells where the centre of a rotation
`ψ` lies. A wall that neither crosses its image nor is reversed has the centre on one side, and its other side is
*small*: it is disjoint from its image. Among the walls of finitely many curves, those *nearest* to the centre are the
ones with a maximal small side. We show that they exist, and how they can overlap.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {ψ : Perm T.Circle} {Λ : Set T.Circle} {u v w x y z : T.Circle}

/-- A finite set of points has a last one, as seen from `p`. -/
theorem exists_furthest {α β : Type} [LinearOrder β] {s : Set α} (fin : s.Finite) (some : s.Nonempty) (p : β)
    (f : α → β) : ∃ a ∈ s, ∀ b ∈ s, ¬ Ccw p (f a) (f b) :=
  have ⟨a, ha, least⟩ := fin.exists_minimalFor (fun a => {x | Ccw p (f a) x}) s some
  ⟨a, ha, fun _ hb h => not_ccw_self_right (least hb (fun _ => h.trans) h)⟩

/-- `Λ` consists of the walls of finitely many curves. -/
def FewCurves (Λ : Set T.Circle) : Prop := ∃ s : Finset T.Circle, Λ = ⋃ c ∈ s, c.walls

theorem FewCurves.walls_subset (h : FewCurves Λ) (hx : x ∈ Λ) : x.walls ⊆ Λ := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 hx
  exact fun y hy => Set.mem_iUnion₂.2 ⟨c, hc, Circle.walls_eq hx ▸ hy⟩

theorem FewCurves.rev_mem (h : FewCurves Λ) (hx : x ∈ Λ) : x.rev ∈ Λ :=
  h.walls_subset hx (Circle.rev_mem_walls x.self_mem_walls)

theorem FewCurves.slide_mem (h : FewCurves Λ) (y : T.Circle) (k : ℤ) (hx : x ∈ Λ) : slide y k x ∈ Λ :=
  h.walls_subset hx (slide_mem_walls y k x.self_mem_walls)

/-- To see that a set of walls is finite, we may look at one curve at a time. -/
theorem FewCurves.finite (h : FewCurves Λ) {A : Set T.Circle} (sub : A ⊆ Λ) (each : ∀ z ∈ A, (A ∩ z.walls).Finite) :
    A.Finite := by
  obtain ⟨s, rfl⟩ := h
  refine (s.finite_toSet.biUnion (t := fun c => A ∩ c.walls) fun c _ => ?_).subset fun z hz => ?_
  · obtain none | ⟨z, hz, mem⟩ := (A ∩ c.walls).eq_empty_or_nonempty
    exacts [none ▸ Set.finite_empty, Circle.walls_eq mem ▸ each z hz]
  · obtain ⟨c, hc, mem⟩ := Set.mem_iUnion₂.1 (sub hz)
    exact Set.mem_iUnion₂.2 ⟨c, hc, hz, mem⟩

/-- If some wall lies on the left of `x`, then every wall on its right has a translate on its left. -/
theorem exists_wall_nested (h : x.Nested y) (hz : x.rev.Nested z) : ∃ w ∈ z.walls, x.Nested w := by
  have right : Ccw y.rev z y ∧ Ccw y.rev z.rev y ∧ Ccw y.rev x y ∧ Ccw z z.rev y := by by_picture [back x, h, hz]
  obtain ⟨k, hk, -⟩ := exists_slide_between (y := y.rev) (u := x) (v := z) (by simpa using right.2.2.1)
    (by simpa using right.1)
  refine ⟨_, slide_mem_walls y (k + 1) z.self_mem_walls, ?_⟩
  have h₁ := ccw_slide y (k + 1) hk
  have h₂ := ccw_slide y (k + 1) right.1
  have h₃ := ccw_slide y (k + 1) right.2.2.2
  simp only [slide_along_rev, slide_slide, add_neg_cancel, slide_zero, slide_self, slide_rev_self] at h₁ h₂ h₃
  rw [← rev_slide] at h₃
  by_picture [h, h₁, h₂, h₃]

/-- The side of `x` is disjoint from its image. -/
def Small (ψ : Perm T.Circle) (x : T.Circle) : Prop := x.rev.Nested (ψ x)

theorem Small.nested (h : Small ψ x) (hψ : ψ ∈ T.mod) (hy : x.Nested y) : Small ψ y := by
  by_picture [back x, h, hy, back y, (Circle.nested_apply_iff hψ).2 hy]

theorem Small.not_rev (h : Small ψ x) (hψ : ψ ∈ T.mod) : ¬ Small ψ x.rev := by
  rw [Small, ← Circle.rev_apply hψ]
  by_picture [back x, back x.rev, h, back (ψ x)]

theorem small_apply (hψ : ψ ∈ T.mod) : Small ψ (ψ x) ↔ Small ψ x := by
  rw [Small, Circle.rev_apply hψ, Circle.nested_apply_iff hψ, Small]

/-- The side of `x` is a maximal small one, so that no wall of `Λ` passes between `x` and the centre. -/
structure Nearest (Λ : Set T.Circle) (ψ : Perm T.Circle) (x : T.Circle) : Prop where
  mem : x ∈ Λ
  small : Small ψ x
  maximal : ∀ y ∈ Λ, y.Nested x → ¬ Small ψ y

/-- Every small side lies in a maximal one, since only finitely many walls lie between a wall and its image. -/
theorem Small.exists_nearest (h : Small ψ x) (hψ : ψ ∈ T.mod) (few : FewCurves Λ) (hx : x ∈ Λ) :
    ∃ z, Nearest Λ ψ z ∧ (z = x ∨ z.Nested x) := by
  by_cases max : ∀ y ∈ Λ, y.Nested x → ¬ Small ψ y
  · exact ⟨x, ⟨hx, h, max⟩, .inl rfl⟩
  obtain ⟨y, hy, above, small⟩ : ∃ y ∈ Λ, y.Nested x ∧ Small ψ y := by simpa using max
  have misses {z : T.Circle} (hz : z.Nested y) (small : Small ψ z) : (ψ y).rev.Nested z :=
    nested_rev_comm.1 (nested_trans small ((Circle.nested_apply_iff hψ).2 hz))
  have fin : {z ∈ Λ | z.Nested y ∧ Small ψ z}.Finite := few.finite (fun _ h => h.1) fun z ⟨_, hz, small⟩ => by
    obtain ⟨u, hu, inner⟩ := exists_wall_nested above (nested_rev.2 hz)
    obtain ⟨v, hv, outer⟩ := exists_wall_nested ((Circle.nested_apply_iff hψ).2 above) (misses hz small)
    rw [Circle.walls_eq (Circle.rev_mem_walls z.self_mem_walls)] at hu
    rw [← Circle.walls_eq (Circle.rev_mem_walls hv)] at hu ⊢
    exact (Circle.finite_nested hu).subset fun w ⟨⟨_, hw, small⟩, mem⟩ =>
      ⟨mem, nested_trans (nested_rev.2 outer) (misses hw small), nested_trans hw inner⟩
  obtain ⟨z, hz, last⟩ := exists_furthest (fin.insert y) ⟨y, .inl rfl⟩ x Circle.rev
  have ⟨mem, lies, small⟩ : z ∈ Λ ∧ z.Nested x ∧ Small ψ z := by
    rcases hz with rfl | ⟨mem, hz, small⟩
    exacts [⟨hy, above, small⟩, ⟨mem, nested_trans hz above, small⟩]
  refine ⟨z, ⟨mem, small, fun w hw bigger small => last w (.inr ⟨hw, ?_, small⟩) (by by_picture [lies, bigger])⟩,
    .inr lies⟩
  rcases hz with rfl | hz
  exacts [bigger, nested_trans bigger hz.2.1]

/-- `ψ` permutes the walls `Λ` of finitely many curves, and each of these walls has a small side. -/
structure Surrounds (Λ : Set T.Circle) (ψ : Perm T.Circle) : Prop where
  few : FewCurves Λ
  mem_mod : ψ ∈ T.mod
  apply_mem : ∀ x, ψ x ∈ Λ ↔ x ∈ Λ
  small : ∀ x ∈ Λ, Small ψ x ∨ Small ψ x.rev

/-- A wall has a small side, or crosses its image, or is reversed or fixed, or has a side that is mapped into itself. -/
theorem small_or (hψ : ψ ∈ T.mod) (x : T.Circle) : (Small ψ x ∨ Small ψ x.rev) ∨ x.Transverse (ψ x) ∨ ψ x = x.rev ∨
    ψ x = x ∨ x.Nested (ψ x) ∨ x.rev.Nested (ψ x.rev) := by
  simp only [Small, Circle.Nested, ← Circle.rev_apply hψ, Circle.rev_rev]
  by_picture [x.rev_ne, (ψ x).rev_ne, ends (ψ x) x]

namespace Surrounds

variable (S : Surrounds Λ ψ)
include S

theorem nearest_apply (h : Nearest Λ ψ x) : Nearest Λ ψ (ψ x) :=
  ⟨(S.apply_mem x).2 h.mem, (small_apply S.mem_mod).2 h.small, ψ.surjective.forall.2 fun y => by
    simpa only [S.apply_mem, Circle.nested_apply_iff S.mem_mod, small_apply S.mem_mod] using h.maximal y⟩

/-- Every side that misses a maximal one is small. -/
theorem small_of_misses (h : Nearest Λ ψ x) (hz : z ∈ Λ) (misses : x.rev.Nested z) : Small ψ z :=
  (S.small z hz).resolve_right (h.maximal _ (S.few.rev_mem hz) (nested_rev_comm.1 misses))

/-- Two small sides do not cover the circle. -/
theorem not_covers (hx : Small ψ x) (hy : Small ψ y) : ¬ x.Nested y.rev ∧ x ≠ y.rev :=
  ⟨fun h => hy.not_rev S.mem_mod (hx.nested S.mem_mod h), fun h => hy.not_rev S.mem_mod (h ▸ hx)⟩

/-- Two maximal sides are equal, overlap at one end, or are disjoint. -/
theorem nearest_cases (hx : Nearest Λ ψ x) (hy : Nearest Λ ψ y) :
    x = y ∨ x.Follows y ∨ y.Follows x ∨ x.rev.Nested y := by
  by_picture [back x, back y, ends x y, S.not_covers hx.small hy.small, mt (hx.maximal y hy.mem) (not_not.2 hy.small),
    mt (hy.maximal x hx.mem) (not_not.2 hx.small)]

/-- A small side that follows a maximal one lies in a maximal side that follows it too. -/
theorem exists_nearest_follows (hy : Nearest Λ ψ y) (hu : u ∈ Λ) (small : Small ψ u) (follows : u.Follows y) :
    ∃ z, Nearest Λ ψ z ∧ z.Follows y ∧ ¬ Ccw y z.rev u.rev := by
  obtain ⟨z, hz, rfl | lies⟩ := small.exists_nearest S.mem_mod S.few hu
  · exact ⟨z, hz, follows, by simp⟩
  · exact ⟨z, hz, by by_picture [back y, follows, lies, ends y z, S.nearest_cases hy hz]⟩

/-- Only finitely many nearest walls follow `y`, because no two of them are translates along `y`. -/
theorem finite_nearest_follows (y : T.Circle) : {z | Nearest Λ ψ z ∧ z.Follows y}.Finite := by
  refine S.few.finite (fun _ h => h.1.mem) fun c _ => ?_
  obtain ⟨s, listed⟩ := y.finite_transverse c
  choose! k hk using listed
  refine Set.Finite.of_finite_image (f := fun z => slide y (k z) z) (s.finite_toSet.subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hk z hz.2 (.inl hz.1.2)
  rintro u ⟨⟨hu, follows⟩, -⟩ v ⟨⟨hv, -⟩, -⟩ same
  have eq : slide y (-k v + k u) u = v := by simpa using congrArg (slide y (-k v)) same
  rcases lt_trichotomy (-k v + k u) 0 with h | h | h
  · exact (hv.maximal u hu.mem (by simpa [eq] using slide_nested follows h) hu.small).elim
  · simpa [h] using eq
  · exact (hu.maximal v hv.mem (by simpa [eq] using slide_nested follows h) hv.small).elim

/-- A wall that follows `y` has a small translate along `y`. -/
theorem exists_small_slide (hu : u ∈ Λ) (follows : u.Follows y) : ∃ k, Small ψ (slide y k u) := by
  by_contra! none
  have small (k : ℤ) : Small ψ (slide y k u).rev := (S.small _ (S.few.slide_mem y k hu)).resolve_left (none k)
  -- The other sides exhaust the circle, so one of them contains an end of the image of the first.
  obtain ⟨p, inside, ne⟩ : ∃ p, Ccw (ψ u.rev) p (ψ u.rev).rev ∧ p ≠ y.rev := by
    have inner : (ψ u.rev).Nested (ψ (slide y 1 u).rev) :=
      (Circle.nested_apply_iff S.mem_mod).2 (nested_rev.2 (by simpa using slide_nested follows one_pos))
    by_cases eq : ψ (slide y 1 u).rev = y.rev
    exacts [⟨_, inner.2, eq ▸ Circle.rev_ne _⟩, ⟨_, inner.1.trans inner.2, eq⟩]
  have within {k : ℤ} (neg : k < 0) : Ccw (slide y k u) p (slide y k u).rev := by
    have bigger : (slide y k u).rev.Nested u.rev := nested_rev.2 (by simpa using slide_nested follows neg)
    have := nested_trans (small k) ((Circle.nested_apply_iff S.mem_mod).2 bigger)
    rw [Circle.rev_rev] at this
    by_picture [this, inside]
  obtain ⟨k, neg, outside⟩ := ((Filter.eventually_lt_atBot 0).and (eventually_notMem_side follows ne)).exists
  exact outside (within neg)

/-- If three walls follow each other and the outer two are nearest, then they cross the middle one close together. -/
theorem close (hx : Nearest Λ ψ x) (hz : Nearest Λ ψ z) (h : y.Follows x) (h' : z.Follows y) : Close y x.rev z := by
  refine ⟨fun k => (S.not_covers hz.small hx.small).1 (nested_trans k ?_), fun k => ?_⟩
  · simpa using slide_nested (rev_follows.2 h) two_pos
  · exact hz.maximal _ (S.few.slide_mem y 2 hz.mem) (by simpa using slide_nested h' two_pos)
      (S.small_of_misses hx (S.few.slide_mem y 2 hz.mem) k)

end Surrounds

end Lines

end MappingClasses
