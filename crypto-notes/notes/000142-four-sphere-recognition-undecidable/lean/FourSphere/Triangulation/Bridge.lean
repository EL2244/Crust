import FourSphere.Triangulation.PiecewiseLinear
import FourSphere.Semilinear.Cells
import FourSphere.Tubes.Basic

/-!
# Continuous semilinear maps are piecewise linear

This connects the rational PL topology in which the proofs are done with the definitions in the statements.
-/
namespace FourSphere

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] {f : E → F} {A : Set E} {N : Set F} {n : ℕ}

theorem IsFiniteDimensional.of_coords (X : Set E) : IsFiniteDimensional X :=
  ⟨_, Coords.coord, Coords.coord.symm.toLinearMap, Coords.coord.continuous, fun x _ => Coords.coord.symm_apply_apply x⟩

theorem isConvexPolyhedron_closedCell (L : List Inequality) (x : E) : IsConvexPolyhedron (closedCell L x) := by
  induction L with
  | nil => exact ⟨∅, by simp [closedCell]⟩
  | cons a L ih =>
    have half (q : Prop) (A : E →ᵃ[ℝ] ℝ) : IsConvexPolyhedron {y | q → A y ≤ 0} := by
      by_cases h : q
      exacts [⟨{A}, by simp [h]⟩, ⟨∅, by simp [h]⟩]
    convert ((half (0 ≤ form a x) (-form a)).inter (half (form a x ≤ 0) (form a))).inter ih using 1
    ext y
    simp only [closedCell, mem_inter_iff, mem_ofPred_eq, List.forall_mem_cons, AffineMap.coe_neg, Pi.neg_apply]
    exact and_congr_left' (by grind)

/-- Finitely many semilinear sets are unions of the same cells. -/
theorem exists_common_cells (l : List (Set E)) (h : ∀ S ∈ l, IsSemilinear S) :
    ∃ L : List Inequality, ∀ S ∈ l, IsUnionOfCells L S := by
  choose! φ h using h
  exact ⟨l.flatMap fun S => (φ S).flatten, fun S hS =>
    Formula.isUnionOfCells (h S hS) fun a ha => List.mem_flatMap.2 ⟨S, hS, ha⟩⟩

/-- A semilinear map is affine on each cell, and where it is continuous, on the closure of the cell. -/
theorem IsSemilinearMap.isPLOn (hf : IsSemilinearMap f) (hA : IsSemilinear A) (cont : ContinuousOn f A) :
    IsPLOn f A := by
  classical
  obtain ⟨l, cover, affine⟩ := hf.exists_affine_pieces
  obtain ⟨L, hL⟩ := exists_common_cells (A :: l) (List.forall_mem_cons.2 ⟨hA, fun C hC => (affine C hC).1⟩)
  rw [List.forall_mem_cons] at hL
  obtain ⟨P, mem, all, -⟩ := exists_representatives L A
  refine ⟨P.image (closedCell L), fun x hx => ?_, Finset.forall_mem_image.2 fun p hp => ?_⟩
  · obtain ⟨p, hp, hx⟩ := all x hx
    exact ⟨_, Finset.mem_image_of_mem _ hp, hx.1⟩
  obtain ⟨C, hC, inC⟩ := cover p
  obtain ⟨-, -, B, b, eq⟩ := affine C hC
  let g := B.toAffineMap + AffineMap.const ℝ E b
  have onCell : EqOn f g (cell L p) := fun y hy => eq y (hL.2 C hC p inC hy)
  exact ⟨isConvexPolyhedron_closedCell L p, g, onCell.of_subset_closure (cont.mono inter_subset_left)
    (g.isPLOn.continuousOn (.of_coords _)) (fun y hy => ⟨hL.1 p (mem p hp) hy, hy.1⟩)
    fun y hy => closedCell_subset_closure hy.2⟩

namespace IsPLEmb

theorem isPLHomeomorphism (h : IsPLEmb f A N) (hA : IsSemilinear A) : IsPLHomeomorphism f A (f '' A) := by
  obtain ⟨g, hg, left⟩ := h.exists_inverse hA
  exact ⟨g, h.isSemilinear.isPLOn hA h.continuousOn, hg.isSemilinear.isPLOn (by semilinear) hg.continuousOn,
    mapsTo_image _ _, hg.mapsTo, left, by rintro _ ⟨x, hx, rfl⟩; rw [left x hx]⟩

theorem isChart {χ : R n → E} (h : IsPLEmb f A N) (hA : IsSemilinear A) (chart : IsChart χ A) : IsChart (f ∘ χ) N :=
  ((h.isPLHomeomorphism hA).isChart (.of_coords _) (.of_coords _) chart).enlarge h.isOpenIn_image

theorem isPLManifold (h : IsPLEmb f A N) (hA : IsSemilinear A) (manifold : IsPLManifold n N) : IsPLManifold n A :=
  (PLHomeomorphic.symm ⟨f, h.isPLHomeomorphism hA⟩).isPLManifold (.of_coords _) (.of_coords _)
    (manifold.of_isOpenIn (.of_coords _) h.isOpenIn_image)

theorem isChart_self {χ : R n → F} (h : IsPLEmb χ (ball 0 1) N) : IsChart χ N :=
  ⟨_, h.isOpenIn_image, h.isPLHomeomorphism (by semilinear)⟩

/-- An embedded open set of `ℝⁿ` contains an embedded cube. -/
theorem exists_ball {ψ : R n → F} {U : Set (R n)} (h : IsPLEmb ψ U N) (hU : IsSemilinear U) (isOpen : IsOpen U)
    (ne : U.Nonempty) : ∃ χ : R n → F, IsPLEmb χ (ball 0 1) N := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨ε, small⟩ := Metric.isOpen_iff.1 isOpen x hx
  obtain ⟨p, ⟨pos, sub⟩, rational⟩ :=
    IsSemilinear.exists_isRational (S := {p : R n × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ U}) (by semilinear) ⟨(x, ε), small⟩
  exact ⟨_, h.comp ⟨isOpenEmb_similarity p.1 pos (by rwa [mul_one]), by semilinear⟩⟩

end IsPLEmb

theorem IsPLEquiv.isPLHomeomorphism (h : IsPLEquiv f A N) : IsPLHomeomorphism f A N :=
  h.image_eq ▸ h.toIsPLEmb.isPLHomeomorphism h.source

theorem IsPLEquiv.plHomeomorphic (h : IsPLEquiv f A N) : PLHomeomorphic A N := ⟨f, h.isPLHomeomorphism⟩

/-- A continuous semilinear bijection from a compact set is a PL homeomorphism. -/
theorem IsPLEquiv.of_bijOn (hf : IsSemilinearMap f) (hA : IsSemilinear A) (compact : IsCompact A)
    (cont : ContinuousOn f A) (bij : BijOn f A N) : IsPLEquiv f A N :=
  ⟨⟨bij.image_eq ▸ .of_isCompact compact cont bij.injOn, hf⟩, hA, bij.image_eq⟩

end FourSphere
