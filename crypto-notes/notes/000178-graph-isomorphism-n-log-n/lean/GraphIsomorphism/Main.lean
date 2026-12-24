import GraphIsomorphism.Codes
import GraphIsomorphism.Degree.Algorithm
import GraphIsomorphism.Reductions
import GraphIsomorphism.Statements

/-!
# The results

The proof runs from the inside of the algorithm outward, as in the paper.

1. A **deduction** (`deduction`, Theorem 10.2) faces a large alternating group. It finds an asymmetry on short tuples
   (`GiantCase.exists_pattern`), matches it (`matching`), and keeps one coset of a proper subgroup. The tuples are short
   because an orbit has few copies of `A₅` to lose (`two_pow_copies_le`). The matching makes queries to an oracle.
2. With deductions, **Luks's recursion** takes time `n ^ O(log n)` (`Luks.strings`, Theorem 11.2).
3. A query is answered by **five guesses** and polynomially many deductions, whose own queries have half the size
   (`Halving.five_guesses`, Theorem 12.1). So the oracle is not needed (`answers`, Corollary 12.4).

`ptime_solution` puts the last two together. Here each problem is written as an instance of string isomorphism, and the
solution is written out by generators.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups

/-- **Theorem 1.1.** -/
theorem string_isomorphism : StringIsomorphism := fun schreier cameron => by
  refine ⟨fun I => describe I.toInstance.solution,
    polyTimeIn_of_padded (by polytime) (by polytime) fun e input time => ?_, StringInput.described_solution⟩
  have := ptime_solution schreier cameron (I := StringInput.toInstance) time (by polytime) (by polytime) .self
    (by polytime) (by simp) fun _ => invariant_univ
  polytime

open Classical in
/-- **Corollary 1.2.** -/
theorem isomorphism_of_graphs : IsomorphismOfGraphs := fun schreier cameron =>
  ⟨fun I => (matrixIsos (adjacency I.2.1) (adjacency I.2.2)).Nonempty,
    polyTimeIn_of_padded PTime.self.sigmaFst PTime.self.sigmaFst fun _ input time => .decide <| .cosetNonempty <|
      ptime_matrixIsos schreier cameron time input.sigmaFst (ptime_adjacency input.sigmaSnd.fst)
        (ptime_adjacency input.sigmaSnd.snd),
    fun _ _ _ => decide_eq_true_iff.trans nonempty_matrixIsos⟩

/-- **Corollary 1.2**, for the automorphism group. -/
theorem automorphism_group : AutomorphismGroup := fun schreier cameron => by
  refine ⟨fun I => generatorList (groupOf (matrixIsos (adjacency I.2) (adjacency I.2))),
    polyTimeIn_of_padded PTime.self.sigmaFst PTime.self.sigmaFst fun _ input time => ?_, fun n X g => ?_⟩
  · have hX := ptime_adjacency input.sigmaSnd
    exact (ptime_matrixIsos schreier cameron time input.sigmaFst hX hX).groupOf.coeSubgroup.generators.sorted
  · have coset : IsCoset (matrixIsos (adjacency X) (adjacency X)) := matrixIsos_eq .. ▸ isCoset_isos invariant_univ
    rw [generated_generatorList, ← mem_matrixIsos, coset.mem_iff (b := 1) fun _ _ => rfl, inv_one, one_mul]

/-- **Corollary 1.2**, for coset intersection. -/
theorem coset_intersection : CosetIntersection := fun schreier cameron => by
  refine ⟨fun I => describe (described I.2.1 ∩ described I.2.2),
    polyTimeIn_of_padded PTime.self.sigmaFst PTime.self.sigmaFst fun e input time => ?_,
    fun _ C D => described_describe ((isCoset_described C).inter (isCoset_described D))⟩
  have hn := input.sigmaFst
  have := ptime_inter schreier cameron time hn (ptime_described hn input.sigmaSnd.fst)
    (ptime_described hn input.sigmaSnd.snd) fun _ => ⟨isCoset_described _, isCoset_described _⟩
  polytime

/-- **Theorem 1.3.** -/
theorem restricted_string_isomorphism : RestrictedStringIsomorphism := fun schreier gns => by
  refine ⟨fun I => describe I.1.2.toInstance.solution,
    polyTimeIn_of_padded (n := fun I : RestrictedInput => I.1.2.n) (d := fun I => I.1.1) (by polytime) (by polytime)
      fun e input time => ?_, fun _ I _ => I.described_solution⟩
  have := ptime_solution_of_inGamma schreier gns (e := e) (I := fun I => I.1.2.toInstance) (d := fun I => I.1.1)
    (by simpa using time) (by polytime) (by polytime) (fun I => I.2.1) (by polytime) (fun _ => invariant_univ)
    fun I => I.2.2
  polytime

open Classical in
/-- **Corollary 1.4.** -/
theorem bounded_degree : BoundedDegree := fun schreier gns => by
  have degree {e : GraphPair → Tree} (input : PTime e fun I => I) : PTime e fun I => max 2 I.2.1.maxDegree :=
    (PTime.const 2).maxNat (ptime_maxDegree input.sigmaSnd.fst)
  refine ⟨fun I => (matrixIsos (adjacency I.2.1) (adjacency I.2.2)).Nonempty,
    polyTimeIn_of_padded PTime.self.sigmaFst (degree .self) fun e input time => .decide (.cosetNonempty ?_),
    fun _ _ _ => decide_eq_true_iff.trans nonempty_matrixIsos⟩
  refine Degree.ptime_isomorphisms schreier gns (by simpa using time) (degree input) (fun _ => le_max_left ..)
    (ptime_adjacency input.sigmaSnd.fst) (ptime_adjacency input.sigmaSnd.snd)
    (fun I v => le_trans ?_ ((I.2.1.degree_le_maxDegree v).trans (le_max_right ..)))
    fun I _ _ => decide_eq_decide.2 (SimpleGraph.adj_comm ..)
  exact Finset.card_le_card fun w h => by simpa [adjacency] using h

open Classical in
/-- Whatever can be computed in polynomial time with an oracle for graph isomorphism, be it a bit or a longer answer. -/
theorem reducible_functions (schreier : Schreier) (cameron : Cameron) {α β : Type} [Coded α] [Coded β] {f : α → β}
    (reduces : PolyTimeWith (fun I : GraphPair => decide (Nonempty (I.2.1 ≃g I.2.2))) f) :
    PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) f := by
  obtain ⟨test, fast, right⟩ := isomorphism_of_graphs schreier cameron
  obtain rfl : test = fun I => decide (Nonempty (I.2.1 ≃g I.2.2)) := funext fun I => by simp [← right]
  exact polyTimeIn_of_reduces reduces vertices_le_codeLength fast

open Classical in
/-- **Problems that reduce to graph isomorphism.** -/
theorem reducible_problems : ReducibleProblems := fun schreier cameron _ _ A reduces =>
  ⟨(· ∈ A), reducible_functions schreier cameron reduces, fun _ => decide_eq_true_iff⟩

open Classical Codes in
/-- **Codes with trivial hull.** Their orthogonal projectors are compared as matrices. -/
theorem code_equivalence : CodeEquivalence := fun schreier cameron _ _ _ _ =>
  ⟨fun I => (matrixIsos (projector I.2.2.2) (projector I.2.2.1)).Nonempty,
    polyTimeIn_of_padded PTime.self.sigmaFst PTime.self.sigmaFst fun _ input time => .decide <| .cosetNonempty <|
      ptime_matrixIsos schreier cameron time input.sigmaFst (ptime_projector input.sigmaFst input.sigmaSnd.sigmaSnd.snd)
        (ptime_projector input.sigmaFst input.sigmaSnd.sigmaSnd.fst),
    fun _ _ _ _ hG hH => decide_eq_true_iff.trans (permEquivalent_iff hG hH).symm⟩

end GraphIsomorphism
