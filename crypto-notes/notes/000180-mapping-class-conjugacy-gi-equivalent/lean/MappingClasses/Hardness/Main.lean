import Shared.Algebra.Groups.FreeGroup
import MappingClasses.Statements
import MappingClasses.Frames.Twists
import MappingClasses.Groups.MarkingTime
import MappingClasses.Hardness.Weight
import MappingClasses.Tracing.Curves

/-!
# From graphs to mapping classes

This completes the easy half of Theorem 1.1(a). It remains to write down the class of a graph in polynomial time. We
write it as a word in Dehn twists, and convert the word to coordinates by `Frames/Twists`.
-/

noncomputable section

namespace MappingClasses.Hardness

open Complexity

variable (n : ℕ) (G : GraphCode)

/-- A neck or a hole, multiplied out as a deck transformation. -/
def curveLift (k : Curve n) : Lift :=
  (tubes n).T.product ((curveWord rowOrColumn (allOf _) k).map fun l =>
    if l.2 then (tubes n).petal l.1 else ((tubes n).petal l.1)⁻¹)

theorem curveLift_eq (k : Curve n) : (curveLift n k).1 = ((tubes n).iso (curve rowOrColumn (allOf _) k)).1 := by
  have petal (a) : IsLift (tubes n).T (tubes n).T ((tubes n).petal a).1 := .of_mem ((tubes n).iso_of a ▸ Subtype.prop _)
  rw [curveLift, Triangulation.product_eq, ← mk_curveWord]
  · induction curveWord rowOrColumn (allOf _) k with
    | nil => exact (congrArg Subtype.val (map_one (tubes n).iso)).symm
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih, FreeGroup.mk_cons]
      cases l.2 <;> simp [(tubes n).iso_of]
  · refine List.forall_mem_map.2 fun l _ => ?_
    split_ifs
    exacts [petal _, (petal _).inv]

/-- The word in Dehn twists that belongs to a graph. -/
def graphWord : TwistWord :=
  (allOf (Curve n)).map fun k => (canFind_systemCode.run ((tubes n).T, [curveLift n k]),
    ⟨handedness (curveLift n k).1 * twists (graphMatrix G (n + 2)) k⟩)

theorem systemCode_curveLift (k : Curve n) : canFind_systemCode.run ((tubes n).T, [curveLift n k]) =
    (tubes n).T.systemCode ((tubes n).T.axes (curveLift n k).1) := by
  have simple := curveLift_eq n k ▸ isCurve_curve n k
  generalize curveLift n k = γ at simple
  have axes : (tubes n).T.curves [γ] = (tubes n).T.axes γ.1 := by simp [Triangulation.curves, Triangulation.axes_eq]
  have system : (tubes n).T.IsCurveSystem ((tubes n).T.axes γ.1) := (simple.isTwisting 1).isCurveSystem
  rw [← axes] at system ⊢
  exact canFind_systemCode.spec ((tubes n).T, [γ]) system

/-- The word spells the class of the graph. -/
theorem spells_graphWord : (tubes n).T.Spells (graphWord n G) (graphTwist n G) := by
  unfold graphWord graphTwist
  induction allOf (Curve n) with
  | nil => exact .nil
  | cons k L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, twistAlong, ← zpow_natCast, ← zpow_mul, systemCode_curveLift,
      curveLift_eq]
    exact ih.cons _ (isCurve_curve n k) ((isCurve_curve n k).isTwist_iff.2 rfl)

/-- Its exponents are bounded and its curves are short. -/
theorem short_graphWord :
    ∀ letter ∈ graphWord n G, letter.2.val.natAbs ≤ 8 ∧ ∀ c ∈ letter.1, c.val ≤ (tubes n).T.size ^ 4 := by
  refine List.forall_mem_map.2 fun k _ => ⟨?_, ?_⟩
  · have : twists (graphMatrix G (n + 2)) k ≤ 8 := by
      rcases k with (_ | _) | _ | _ <;> simp [twists, graphMatrix_bounds]
    simp only [handedness]
    split_ifs <;> omega
  · simpa only [systemCode_curveLift, curveLift_eq] using systemCode_curve_le n k

theorem polyTime_tubes : PolyTime fun n => (tubes n).T :=
  (ptime_marking_T (W := boundary) (by polytime) isBoundaryWord_boundary).polyTime

/-- It can be written down in polynomial time. -/
theorem polyTime_graphWord : PolyTime fun p : ℕ × GraphCode => graphWord p.1 p.2 := by
  have petal : PolyTime fun p : Σ n, Tube n ⊕ Tube n => (tubes p.1).petal p.2 :=
    (ptime_marking_petal (by polytime) (fun p : Σ n, Tube n ⊕ Tube n => isBoundaryWord_boundary p.1)
      (by polytime)).polyTime
  have curve : PolyTime fun p : Σ n, Curve n => curveLift p.1 p.2 := by polytime [polyTime_tubes]
  polytime [polyTime_tubes]

/-- **Theorem 1.1(a),** from graphs to words in Dehn twists. -/
theorem _root_.MappingClasses.graphIsomorphismReducesToWords : HardForWords := by
  intro closed
  refine ⟨fun (G, H) => ((tubes (G.1 + H.1)).T, graphWord (G.1 + H.1) G, graphWord (G.1 + H.1) H),
    by polytime [polyTime_tubes, polyTime_graphWord], fun G H => ?_⟩
  exact ⟨graphClass (G.1 + H.1) G closed, graphClass (G.1 + H.1) H closed, _, _, rfl, rfl, rfl, spells_graphWord ..,
    spells_graphWord .., List.forall_mem_append.2 ⟨short_graphWord _ _, short_graphWord _ _⟩,
    isomorphic_iff_conjugate _ G H (by omega) (by omega) closed⟩

/-- **Theorem 1.1(a),** from graphs to classes in coordinates. -/
theorem _root_.MappingClasses.graphIsomorphismReduces (closed : Bool) : GraphIsomorphismReduces closed := by
  obtain ⟨convert, fast, right⟩ := canFind_twistWord
  obtain ⟨reduce, fast', spec⟩ := graphIsomorphismReducesToWords closed
  refine ⟨fun p => (((reduce p).1, closed, convert ((reduce p).1, (reduce p).2.1)),
    ((reduce p).1, closed, convert ((reduce p).1, (reduce p).2.2))), by polytime, fun G H => ?_⟩
  obtain ⟨f, f', w, w', eq, same, kind, spells, spells', -, iff⟩ := spec G H
  exact ⟨f, f', by simp [eq, MappingClass.input, ← same, kind, (right _ _ _ spells).2, (right _ _ _ spells').2],
    same, kind, iff⟩

end MappingClasses.Hardness
