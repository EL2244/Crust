import MappingClasses.Cutting.Cut
import MappingClasses.Cutting.Search
import MappingClasses.Frames.Curves
import MappingClasses.Pieces.Restrict
import MappingClasses.Tracing.Classes

/-!
# Restricting a class to the pieces

`Cut` has chosen one region over each piece. Since we can pass from a piece to the surface and back, we can restrict any
lift that takes one chosen region to another. To find such a lift of a given class, we look for the image of one
boundary curve among the boundary curves of all the pieces. This gives Proposition 9.2(c) of note 000179 on braids, for a
class that preserves the system.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- A lift that takes the region of the piece `i` to that of the piece `j` can be restricted. -/
theorem canFind_induces : CanFind
    (fun ((T, L, i, j, φ) : Triangulation × List Lift × ℕ × ℕ × Lift) =>
      T.IsCurveSystem (T.curves L) ∧ IsLift T T φ.1 ∧ ∃ g, Induces (T.collapse L i) (T.collapse L j) φ.1 g)
    fun (T, L, i, j, φ) (g : Lift) => Induces (T.collapse L i) (T.collapse L j) φ.1 g.1 := by
  refine .of_ptime (f := fun a =>
    ⟨_, ((a.2.1.isPiece _).isLift (a.2.1.isPiece _) a.2.2.1 a.2.2.2.choose_spec).mem_lifts⟩)
    (LiftTime.ptime_mk ?_) fun a => a.2.2.2.choose_spec
  refine .of_forward (fun a => (a.2.1.isPiece _).isLift (a.2.1.isPiece _) a.2.2.1 a.2.2.2.choose_spec) (by polytime)
    (by polytime) (.congr (f := fun ⟨⟨(T, L, i, j, φ), _⟩, y⟩ => T.collapse L j (φ.1 (T.expand L i y)))
      (by polytime) ?_)
  rintro ⟨⟨⟨T, L, i, j, φ⟩, h, hφ, induces⟩, y⟩
  exact ((induces.choose_spec _).trans (congrArg _ (h.collapse_expand i y))).symm

namespace Triangulation

variable (T : Triangulation) (L : List Lift)

/-- The loop around an end of the `i`-th piece, as a closed path of the surface. -/
def boundary (i : ℕ) (y : Cusp) : Lift := T.inclusion L i (toLift ((T.piece L i).loop y))

/-- The name of an end consists of its piece and of one chosen cusp over it. -/
def endName (i : ℕ) (y : Cusp) : ℕ × Cusp := (i, ((T.piece L i).edge ((T.piece L i).puncture y)).1)

/-- The ends of all the pieces. -/
def ends : Finset (ℕ × Cusp) :=
  ((List.range (T.pieceCount L)).flatMap fun i => (T.piece L i).edges.map fun E => T.endName L i E.1).toFinset

section
variable {A : Type} {e : A → Tree} {T : A → Triangulation} {L : A → List Lift} {i : A → ℕ} {y : A → Cusp}

@[ptime] theorem ptime_boundary (hT : PTime e T) (hL : PTime e L) (hi : PTime e i) (hy : PTime e y) :
    PTime e fun a => (T a).boundary (L a) (i a) (y a) := by
  polytime

@[ptime] theorem ptime_ends (hT : PTime e T) (hL : PTime e L) : PTime e fun a => (T a).ends (L a) := by polytime

end

variable {T L} {i j : ℕ} {x y z : Cusp} {γ : Perm Cusp}

theorem puncture_endName : (T.piece L i).puncture (T.endName L i y).2 = (T.piece L i).puncture y := by
  obtain ⟨z, e, lies, eq⟩ := ((T.piece L i).isLeast_puncture y).1
  rw [endName]
  conv_lhs => rw [← eq]
  exact (((T.piece L i).over_edge e).puncture_eq_iff lies).2 (.refl ..)

theorem endName_eq_iff :
    T.endName L i y = T.endName L j z ↔ i = j ∧ (T.piece L i).puncture y = (T.piece L j).puncture z := by
  refine ⟨fun eq => ?_, fun ⟨same, eq⟩ => by rw [endName, eq, same, endName]⟩
  obtain rfl : i = j := congrArg Prod.fst eq
  exact ⟨rfl, by rw [← puncture_endName, eq, puncture_endName]⟩

theorem mem_ends {p : ℕ × Cusp} : p ∈ T.ends L ↔ p.1 < T.pieceCount L ∧ T.endName L p.1 p.2 = p := by
  simp only [ends, edges, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, lt, E, -, rfl⟩
    exact ⟨lt, endName_eq_iff.2 ⟨rfl, puncture_endName⟩⟩
  · rintro ⟨lt, eq⟩
    obtain ⟨z, e, lies, -⟩ := ((T.piece L p.1).isLeast_puncture p.2).1
    exact ⟨p.1, lt, _, ⟨e, e.2, rfl⟩,
      (endName_eq_iff.2 ⟨rfl, (((T.piece L p.1).over_edge e).puncture_eq_iff lies).2 (.refl ..)⟩).trans eq⟩

theorem endName_mem_ends (lt : i < T.pieceCount L) (y : Cusp) : T.endName L i y ∈ T.ends L :=
  mem_ends.2 ⟨lt, endName_eq_iff.2 ⟨rfl, puncture_endName⟩⟩

namespace IsCurveSystem

variable (h : T.IsCurveSystem (T.curves L))
include h

theorem boundary_eq : (T.boundary L i y).1 = T.embed (T.collapse L i) ((T.piece L i).loop y) := by
  have loop := coe_toLift (deck_le_lifts ((T.piece L i).loop_mem y))
  rw [boundary, h.inclusion_eq (loop.symm ▸ loop_mem ..), loop]

theorem boundary_of_side (hγ : γ ∈ T.curves L) (side : T.collapse L i ⁻¹' {y} = leftOf γ) : (T.boundary L i y).1 = γ :=
  h.boundary_eq.trans ((h.isPiece i).embed_eq (h.isCurve γ hγ).mem ((h.isPiece i).induces_loop_of_side hγ side))

theorem boundary_of_cusp (cusp : T.collapse L i ⁻¹' {y} = {x}) : (T.boundary L i y).1 = T.loop x :=
  h.boundary_eq.trans ((h.isPiece i).embed_eq (T.loop_mem x) ((h.isPiece i).induces_loop_of_cusp cusp))

theorem side_endName (side : T.collapse L i ⁻¹' {y} = leftOf γ) :
    ∃ β, T.SameCurve γ β ∧ T.collapse L i ⁻¹' {(T.endName L i y).2} = leftOf β := by
  obtain ⟨g, hg, eq⟩ := puncture_eq_iff.1 (puncture_endName (T := T) (L := L) (i := i) (y := y)).symm
  obtain ⟨δ, hδ, induces⟩ := ((h.isPiece i).mem_deck g).1 hg
  exact ⟨_, ⟨δ, hδ, rfl⟩, eq ▸ induces.fibre_side (preservesOrder_of_mem hδ) side⟩

end IsCurveSystem

end Triangulation

/-- One can find the piece on the right of a curve, and the end of it that the curve bounds. -/
theorem canFind_side : CanFind
    (fun ((T, L, γ) : Triangulation × List Lift × Lift) => T.IsCurveSystem (T.curves L) ∧ γ.1 ∈ T.curves L)
    fun (T, L, γ) ((i, y, δ) : ℕ × Cusp × Lift) =>
      i < T.pieceCount L ∧ δ.1 ∈ T.deck ∧ T.collapse L i ⁻¹' {y} = leftOf (δ.1 * γ.1 * δ.1⁻¹) := by
  refine CanFind.mono
    (Q := fun (T, L, γ) (i, y, δ) => i < T.pieceCount L ∧ δ.1 ∈ T.deck ∧ δ * γ * δ⁻¹ = T.boundary L i y)
    (Cutting.canFind_of_search (fun (T, L, γ) => (sorted (T.ends L)).map fun p =>
      (p.1, p.2, canFind_curveConjugator.run (T, γ, T.boundary L p.1 p.2))) ?_) (fun _ => id) ?_
  · rintro ⟨T, L, γ⟩ ⟨h, hγ⟩
    obtain ⟨i, y, δ, hδ, side⟩ := h.cut.exists_side hγ
    obtain ⟨β, same, side⟩ := h.side_endName side
    replace same : T.SameCurve γ.1 β := .trans ⟨δ, hδ, rfl⟩ same
    rw [← h.boundary_of_side (h.mem_of_sameCurve hγ same) side] at same
    exact ⟨_, List.mem_map_of_mem (mem_sorted.2 (T.endName_mem_ends i.2 y)), i.2,
      (canFind_curveConjugator.spec (T, γ, _) ⟨h.isCurve _ hγ, same⟩).imp_right Subtype.ext⟩
  · rintro ⟨T, L, γ⟩ ⟨i, y, δ⟩ ⟨h, hγ⟩ ⟨lt, hδ, eq⟩
    replace eq : δ.1 * γ.1 * δ.1⁻¹ = _ := congrArg Subtype.val eq
    refine ⟨lt, hδ, ?_⟩
    obtain ⟨x, cusp⟩ | ⟨β, hβ, side⟩ := (h.isPiece i).fibre y
    · exact ((h.isCurve _ (h.conj_mem _ hγ _ hδ)).apply_ne x
        (by rw [eq, h.boundary_of_cusp cusp, T.loop_apply_self])).elim
    · rwa [eq, h.boundary_of_side hβ side]

/-- One can find a lift of a class that takes the region of the piece `i` to a chosen region. We recognize that region
by three cusps that it keeps apart. -/
theorem canFind_image : CanFind
    (fun ((T, L, f, _) : Triangulation × List Lift × Lift × ℕ) =>
      T.IsCurveSystem (T.curves L) ∧ IsLift T T f.1 ∧ Preserves f.1 (T.curves L))
    fun (T, L, f, i) ((j, δ) : ℕ × Lift) => j < T.pieceCount L ∧ δ.1 ∈ T.deck ∧
      let g (y : Cusp) := T.collapse L j ((δ.1 * f.1) (T.expand L i y))
      Ccw (g ⊤) (g 0) (g 1) := by
  refine Cutting.canFind_of_search (fun (T, L, f, i) => (0, 1) :: (T.piece L i).edges.map fun E =>
    let found := canFind_side.run (T, L, f * T.boundary L i E.1 * f⁻¹); (found.1, found.2.2)) ?_
  rintro ⟨T, L, f, i⟩ ⟨h, hf, invariant⟩
  -- If there are no curves, then there is only one region.
  by_cases empty : ∀ γ, γ ∉ T.curves L
  · have injective : Function.Injective (T.collapse L 0) := fun x y eq =>
      ((h.isPiece 0).eq_iff_sameEnd.1 eq).resolve_right fun ⟨γ, hγ, _⟩ => empty γ hγ.1
    have o := hf.ccw ((h.isPiece i).ccw (x := T.expand L i ⊤) (y := T.expand L i 0) (z := T.expand L i 1)
      (by simpa only [h.collapse_expand] using fareyTriangle_base.ccw))
    exact ⟨_, List.mem_cons_self, h.cut.count_pos, one_mem _,
      (h.isPiece 0).ccw_of_ne o (injective.ne o.ne₁₂) (injective.ne o.ne₂₃) (injective.ne o.ne₁₃.symm)⟩
  -- Otherwise the region has a boundary line, and goes to the region on the right of the image of that line.
  obtain ⟨γ, hγ, y, side⟩ : ∃ γ ∈ T.curves L, ∃ y, T.collapse L i ⁻¹' {y} = leftOf γ := by
    have V := (h.isPiece i).isRegion
    obtain ⟨γ, hγ⟩ : ∃ γ, γ ∈ regionOf (T.curves L) (T.collapse L i) := by
      by_contra none
      exact empty fun γ hγ => none ⟨_, (V.inv_mem_iff γ hγ).2 fun mem => none ⟨_, mem⟩⟩
    obtain ⟨β, wall, -⟩ := h.exists_wall V hγ
    exact ⟨β, wall.1.1, ((h.isPiece i).mem_walls_iff wall.1.1).1 wall⟩
  obtain ⟨β, same, side⟩ := h.side_endName side
  have hβ := h.mem_of_sameCurve hγ same
  obtain rfl := h.boundary_of_side hβ side
  obtain ⟨lt, hδ, side'⟩ := canFind_side.spec (T, L, f * T.boundary L i (T.endName L i y).2 * f⁻¹)
    ⟨h, (invariant _).2 hβ⟩
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem
    (List.mem_range.2 ((T.piece L i).puncture_lt y)))), lt, hδ, ?_⟩
  obtain ⟨g, induces, -⟩ := (h.isPiece i).exists_induces_of_fibre (h.isPiece _) (hf.deck_mul hδ)
    ((h.preserves hδ).mul invariant) fun x => (Set.ext_iff.1 side' _).trans <|
      (apply_mem_leftOf_conj (T.preservesOrder_of_mem hδ)).trans <|
        (apply_mem_leftOf_conj hf.preservesOrder).trans (Set.ext_iff.1 side x).symm
  have o := ((h.isPiece i).isLift (h.isPiece _) (hf.deck_mul hδ) induces).ccw fareyTriangle_base.ccw
  rwa [← h.collapse_expand i ⊤, ← h.collapse_expand i 0, ← h.collapse_expand i 1, ← induces, ← induces, ← induces] at o

/-- **One can find the piece to which a class takes the piece `i`, and the restriction.** -/
theorem canFind_restriction : CanFind
    (fun ((T, L, f, _) : Triangulation × List Lift × Lift × ℕ) =>
      T.IsCurveSystem (T.curves L) ∧ IsLift T T f.1 ∧ Preserves f.1 (T.curves L))
    fun (T, L, f, i) ((j, g) : ℕ × Lift) =>
      j < T.pieceCount L ∧ ∃ δ ∈ T.deck, Induces (T.collapse L i) (T.collapse L j) (δ * f.1) g.1 := by
  refine canFind_image.bind ⟨fun ((T, L, f, i), j, δ) => (j, canFind_induces.run (T, L, i, j, δ * f)), by polytime, ?_⟩
  rintro ⟨⟨T, L, f, i⟩, j, δ⟩ ⟨⟨h, hf, invariant⟩, lt, hδ, o⟩
  exact ⟨lt, δ.1, hδ, canFind_induces.spec (T, L, i, j, δ * f) ⟨h, hf.deck_mul hδ,
    (h.isPiece i).exists_induces (h.isPiece j) (hf.deck_mul hδ) ((h.preserves hδ).mul invariant)
      (by simpa only [h.collapse_expand] using fareyTriangle_base.ccw) o⟩⟩

end MappingClasses
