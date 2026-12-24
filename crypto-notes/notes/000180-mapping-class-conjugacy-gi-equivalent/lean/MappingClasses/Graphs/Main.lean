import MappingClasses.Graphs.Colourings
import MappingClasses.Graphs.OfDissections

/-!
# From dissections to graphs

Two dissections give a diagram, the diagram gives two relational structures, and these give two graphs.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

/-- A diagram can be turned into two graphs that are isomorphic exactly when its two classes match. -/
theorem Diagram.canFind_graphs :
    CanFind Diagram.Valid fun Δ (G : GraphCode × GraphCode) => Δ.Matches ↔ Isomorphic G.1 G.2 := by
  obtain ⟨G, fast, iff⟩ := exists_graphs_of_relations (e := enc) (R := fun Δ : Diagram => Δ.Relation true)
    (R' := fun Δ => Δ.Relation false) (by polytime) (.sum (by polytime) (.coeFinset (by polytime))) (by polytime)
    (by polytime)
  exact ⟨G, fast.polyTime, fun Δ valid => valid.matches_iff_relation.trans (iff Δ).symm⟩

/-- **Section 7.4.** Two dissections can be turned into two graphs that are isomorphic exactly when they match. -/
theorem canFind_graphs :
    CanFind (fun ((D, D') : Dissection × Dissection) => (∃ g, D.IsCanonical g) ∧ ∃ g, D'.IsCanonical g)
      fun (D, D') (G : GraphCode × GraphCode) => D.Matches D' ↔ Isomorphic G.1 G.2 :=
  ⟨fun p => Diagram.canFind_graphs.run (canFind_diagram.run p), by polytime, fun p canonical =>
    let ⟨valid, iff, _⟩ := canFind_diagram.spec p canonical
    iff.trans (Diagram.canFind_graphs.spec _ valid)⟩

end MappingClasses
