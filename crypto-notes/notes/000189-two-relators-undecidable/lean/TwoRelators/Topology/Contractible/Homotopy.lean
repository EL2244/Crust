import TwoRelators.Topology.Contractible.Simplices

/-!
# Subsets that can be shrunk to a point

A subset of `X` is *inessential* if it can be shrunk to a point within `X`. Two maps that differ only where both lie in an
inessential set are homotopic, since that set can be crushed first. It follows that an inessential set stays inessential
when a convex cell is attached to it, provided that it retracts onto the part of the cell along which they meet.
-/

noncomputable section

namespace TwoRelators.Realization

open AffineMap (lineMap)
open scoped unitInterval

variable {A X L : Set Point} {f g h : C(Point, Point)}

/-- There is a homotopy from `f` to `g` during which the image of `A` stays in `X`. -/
abbrev HomotopicIn (X A : Set Point) (f g : C(Point, Point)) : Prop := f.HomotopicWith g fun h => Set.MapsTo h A X

theorem HomotopicIn.straight (h : ∀ x ∈ A, segment ℝ (f x) (g x) ⊆ X) : HomotopicIn X A f g :=
  ⟨⟨.affine f g, fun t x hx => h x hx (by rw [segment_eq_image_lineMap]; exact ⟨t, t.2, rfl⟩)⟩⟩

theorem HomotopicIn.congr (H : HomotopicIn X A f g) (eq : Set.EqOn g h A) : HomotopicIn X A f h :=
  H.trans <| HomotopicIn.straight fun x hx => by simpa [← eq hx] using H.some.prop 1 hx

/-- `L` can be shrunk to a point within `X`. -/
def Inessential (X L : Set Point) : Prop := ∃ x₀, HomotopicIn X L (.id _) (.const _ x₀)

theorem Inessential.subset : Inessential X L → L ⊆ X
  | ⟨_, ⟨H⟩⟩, _, hx => by simpa using H.prop 0 hx

theorem Inessential.contractibleSpace (h : Inessential X X) (hX : X.Nonempty) : ContractibleSpace X := by
  obtain ⟨x₀, ⟨H⟩⟩ := h
  obtain ⟨x, hx⟩ := hX
  exact (contractible_iff_id_nullhomotopic X).2 ⟨⟨x₀, by simpa using H.prop 1 hx⟩,
    ⟨⟨⟨fun p => ⟨H (p.1, p.2), H.prop p.1 p.2.2⟩, by fun_prop⟩, by simp, by simp⟩⟩⟩

/-- Two maps that differ only where both lie in an inessential set are homotopic. The function `κ` equals `1` where they
differ, and falls to `0` before they leave the set. -/
theorem Inessential.homotopicIn (hL : Inessential X L) (κ : C(Point, I)) (hf : ∀ x ∈ A, f x ∈ X ∧ (κ x ≠ 0 → f x ∈ L))
    (hg : ∀ x ∈ A, g x ∈ X ∧ (κ x ≠ 0 → g x ∈ L)) (agree : ∀ x ∈ A, κ x = 1 ∨ f x = g x) : HomotopicIn X A f g := by
  obtain ⟨x₀, ⟨H⟩⟩ := hL
  -- Run the contraction of `L` for the time `κ x`.
  have crushed (f : C(Point, Point)) (hf : ∀ x ∈ A, f x ∈ X ∧ (κ x ≠ 0 → f x ∈ L)) :
      HomotopicIn X A f ⟨fun x => H (κ x, f x), by fun_prop⟩ := by
    refine ⟨⟨⟨⟨fun p => H (p.1 * κ p.2, f p.2), by fun_prop⟩, by simp, by simp⟩, fun t x hx => ?_⟩⟩
    by_cases h : κ x = 0
    · simpa [h] using (hf x hx).1
    · exact H.prop _ ((hf x hx).2 h)
  refine ((crushed f hf).congr fun x hx => ?_).trans (crushed g hg).symm
  obtain h | h := agree x hx <;> simp [h]

/-- `r` retracts `L` onto its intersection with `C`. -/
structure IsRetraction (L C : Set Point) (r : C(Point, Point)) : Prop where
  mem : ∀ x ∈ L, r x ∈ L ∩ C
  fixes : ∀ x ∈ L ∩ C, r x = x

/-- A collar of `L` in the cell `C`. It is the set where `κ` is not zero, and `push` moves it into `L`. -/
structure Collar (L C : Set Point) where
  κ : C(Point, I)
  push : C(Point, Point)
  outside : ∀ x ∈ L, κ x = 1 ∧ push x = x
  inside : ∀ x ∈ C, push x ∈ C ∧ (κ x ≠ 0 → push x ∈ L)

/-- **Attaching a cell.** If an inessential set retracts onto its intersection with a convex set, then its union with that
set is inessential. -/
theorem Inessential.union_convex {C : Set Point} {r : C(Point, Point)} (hL : Inessential X L) (convex : Convex ℝ C)
    (nonempty : C.Nonempty) (hC : C ⊆ X) (hr : IsRetraction L C r) (collar : Collar L C) : Inessential X (L ∪ C) := by
  obtain ⟨κ, push, outside, inside⟩ := collar
  obtain ⟨x₀, hx₀⟩ := nonempty
  -- The map `fold` is `r` on `L` and `push` on the cell, so all its values lie in the cell.
  let fold : C(Point, Point) := ⟨fun x => lineMap (push x) (r (push x)) (κ x : ℝ), by fun_prop⟩
  have fold_outside (x) (hx : x ∈ L) : fold x ∈ L ∩ C := by simpa [fold, outside x hx] using hr.mem x hx
  have fold_inside (x) (hx : x ∈ C) : fold x = push x := by
    by_cases h : κ x = 0
    · simp [fold, h]
    · simp [fold, hr.fixes _ ⟨(inside x hx).2 h, (inside x hx).1⟩]
  have first : HomotopicIn X (L ∪ C) (.id _) push := .straight <| by
    rintro x (hx | hx)
    · simpa [outside x hx] using hL.subset hx
    · exact (convex.segment_subset hx (inside x hx).1).trans hC
  have second : HomotopicIn X (L ∪ C) push fold := by
    refine hL.homotopicIn κ ?_ ?_ ?_ <;> rintro x (hx | hx)
    · simp [outside x hx, hx, hL.subset hx]
    · exact (inside x hx).imp_left (hC ·)
    · exact ⟨hC (fold_outside x hx).2, fun _ => (fold_outside x hx).1⟩
    · exact fold_inside x hx ▸ (inside x hx).imp_left (hC ·)
    · exact .inl (outside x hx).1
    · exact .inr (fold_inside x hx).symm
  have third : HomotopicIn X (L ∪ C) fold (.const _ x₀) := .straight <| by
    rintro x (hx | hx)
    · exact (convex.segment_subset (fold_outside x hx).2 hx₀).trans hC
    · exact (convex.segment_subset (fold_inside x hx ▸ (inside x hx).1) hx₀).trans hC
  exact ⟨_, (first.trans second).trans third⟩

end TwoRelators.Realization
