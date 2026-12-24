import MappingClasses.Statements
import MappingClasses.Comparison
import MappingClasses.Graphs.Main
import MappingClasses.Graphs.Quasipolynomial
import MappingClasses.Trees.Main
import MappingClasses.Hardness.Main
import MappingClasses.Growth.Coordinates
import MappingClasses.Closed.Singular.Coordinates

/-!
# The proofs of the results

Every upper bound begins with `compareInputs`, which cuts two classes into pieces, unless it can answer at once. What is
left is to match the ends of the pieces. In general we turn that into a question about two graphs. If the graph of the
pieces has few independent cycles, we search for the matching directly.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- Two graphs that are isomorphic if the answer is yes. -/
def graphsOfAnswer (answer : Bool) : GraphCode × GraphCode :=
  (⟨0, fun _ _ => false⟩, ⟨if answer then 0 else 1, fun _ _ => false⟩)

theorem isomorphic_graphsOfAnswer : ∀ answer, Isomorphic (graphsOfAnswer answer).1 (graphsOfAnswer answer).2 ↔ answer
  | true => iff_of_true ⟨⟨.refl _, Iff.rfl⟩⟩ rfl
  | false => iff_of_false (fun ⟨e⟩ => (e.toEquiv.symm (0 : Fin 1)).elim0) nofun

theorem reduces_to_graph_isomorphism : ReducesToGraphIsomorphism := by
  refine ⟨fun I => (compareInputs I).elim graphsOfAnswer canFind_graphs.run, by polytime, fun f f' => ?_⟩
  dsimp only
  match compareInputs (f.input, f'.input), compareInputs_settles f f' with
  | .inl answer, iff => exact ((isomorphic_graphsOfAnswer answer).trans iff).symm
  | .inr (D, D'), ⟨iff, canonical, _, canonical'⟩ =>
    exact iff.trans (canFind_graphs.spec (D, D') ⟨⟨_, canonical⟩, canonical'⟩)

/-- **Theorem 1.1(a).** -/
theorem equivalent_to_graph_isomorphism : EquivalentToGraphIsomorphism :=
  ⟨reduces_to_graph_isomorphism, graphIsomorphismReduces⟩

/-- **Theorem 1.1(b).** -/
theorem bounded_genus : BoundedGenus := by
  obtain ⟨test, fast, answered, dissected⟩ :=
    exists_timesPoly_test (b := fun I => I.1.1.genus) (by polytime) polyTime_compareInputs
  refine ⟨test, fast, fun f f' => ?_⟩
  match eq : compareInputs (f.input, f'.input), compareInputs_settles f f' with
  | .inl answer, iff => exact answered _ _ eq ▸ iff
  | .inr (D, D'), ⟨iff, canonical, _, canonical'⟩ => exact (dissected _ _ _ eq canonical canonical').trans iff.symm

/-- **Theorem 1.1(c).** -/
theorem periodic_or_pseudoAnosov : PeriodicOrPseudoAnosov := by
  refine ⟨fun I => (compareInputs I).elim id canFind_matches_of_tree.run, by polytime, fun f f' whole => ?_⟩
  dsimp only
  match compareInputs (f.input, f'.input), compareInputs_settles f f' with
  | .inl answer, iff => exact iff
  | .inr (D, D'), ⟨iff, _, tree, canonical'⟩ =>
    exact (canFind_matches_of_tree.spec (D, D') ⟨tree whole, canonical'⟩).trans iff.symm

theorem quasipolynomial : Quasipolynomial := fun schreier cameron =>
  let ⟨_, fast, reduces⟩ := reduces_to_graph_isomorphism
  let ⟨test, time, tests⟩ := exists_quasipolynomial_test schreier cameron fast
  ⟨test, time, fun f f' => (tests _).trans (reduces f f').symm⟩

theorem words_to_coordinates : WordsToCoordinates := canFind_twistWord

theorem products_to_coordinates : ProductsToCoordinates := canFind_classWord

theorem hard_for_words : HardForWords := graphIsomorphismReducesToWords

/-- **Theorem 4.1.** -/
theorem closed_surfaces : ClosedSurfaces := ⟨decomposing_closed, conjugatingPseudoAnosov_closed⟩

theorem punctured_surfaces : PuncturedSurfaces := ⟨decomposing_punctured, conjugatingPseudoAnosov_punctured⟩

end MappingClasses
