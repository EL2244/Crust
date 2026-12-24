import Shared.Complexity.Computability.PartrecTypes
import TwoRelators.Statements
import TwoRelators.Embedding
import TwoRelators.Triviality
import TwoRelators.Higman
import TwoRelators.Magnus
import TwoRelators.Topology.Contractible
import TwoRelators.Topology.PresentationComplex

/-!
# The main theorems

The paper's argument runs through `LongWord` (Section 3), `Encoding` (Section 4), `TwoRelatorGroup` and `Embedding`
(Section 5), and `Balanced` (Section 6). Here it is joined to the classical theorems that the paper cites, all of which are
proved: those of Novikov and Boone, of Magnus, of Higman, and of Hurewicz and Whitehead for acyclic 2-complexes.
-/

namespace TwoRelators

open Complexity

theorem embedding_theorem : EmbeddingTheorem := fun G _ _ =>
  have ⟨k, R, embeds⟩ := embeds_twoRelatorGroup G
  ⟨shortRelator k, longRelator R, embeds⟩

theorem unsolvable_word_problem : UnsolvableWordProblem :=
  have ⟨k, R, unsolvable⟩ := novikov_boone
  ⟨shortRelator k, longRelator R, computablePred_iff_isDecidable.not.2 <|
    not_isDecidable_of_reduction unsolvable translatedWord (computable_translatedWord k) fun _ => translatedWord_mem.symm⟩

theorem minimum_is_two : MinimumIsTwo := by
  obtain ⟨r, s, unsolvable⟩ := unsolvable_word_problem
  refine ⟨⟨2, [r, s], rfl, unsolvable⟩, ?_⟩
  rintro _ ⟨k, R, rfl, hR⟩
  exact Nat.lt_of_not_le fun few => hR (magnus R few)

theorem universal_group : UniversalGroup :=
  have ⟨U, _, _, universal⟩ := higman_universal
  have ⟨r, s, embeds⟩ := embedding_theorem U
  ⟨r, s, fun G _ _ => (universal G).trans embeds⟩

theorem balanced_presentations : BalancedPresentations := by
  refine ⟨balancedAlgorithm, computable_balancedAlgorithm, fun k R w n W output => ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((balancedAlgorithm_numbered R w).symm.trans output)
  exact ⟨by simp [expN, expU], testGroup_trivial, fun hw => ⟨testGroup_infinite hw, testGroup_perfect R w⟩⟩

theorem triviality_is_undecidable : TrivialityIsUndecidable := fun _ => triviality_undecidable_of_tuples

/-- The complex of a balanced presentation of a perfect group is acyclic. So it is contractible if and only if the group is
trivial. It is a union of triangles, so the algorithm may be promised that as well. -/
theorem contractibility_undecidable_of_triangles : ¬∃ algorithm : Finset (Finset ℕ) →. Bool, Partrec algorithm ∧
    ∀ K : FiniteComplex, K.HasDimension 2 → K.IsAcyclic → (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) →
      ∃ answer ∈ algorithm K.finite.toFinset, (answer = true ↔ ContractibleSpace K.realization) := by
  rintro ⟨algorithm, partrec, correct⟩
  refine triviality_undecidable_of_perfect ⟨_, partrec.comp (presentationComplex_computable 2).computable, ?_⟩
  rintro ⟨R, balanced, perfect⟩
  have dimension := presentationComplex_hasDimension Nat.two_pos (List.ne_nil_of_length_eq_add_one balanced)
  have acyclic := presentationComplex_isAcyclic Nat.two_pos balanced perfect
  obtain ⟨answer, output, right⟩ :=
    correct (presentationComplex R) dimension acyclic (presentationComplex_pure Nat.two_pos acyclic)
  rw [FiniteComplex.contractible_iff dimension acyclic, presentationComplex_trivial_iff Nat.two_pos] at right
  simpa [← right] using output

theorem contractibility_is_undecidable : ContractibilityIsUndecidable := fun ⟨algorithm, partrec, correct⟩ =>
  contractibility_undecidable_of_triangles ⟨algorithm, partrec, fun K dimension acyclic _ => correct K dimension acyclic⟩

/-- The same without the promise of acyclicity, as in the abstract. -/
theorem contractibility_undecidable_of_dimension_two :
    ¬∃ algorithm : Finset (Finset ℕ) → Bool, Computable algorithm ∧
      ∀ K : FiniteComplex, K.HasDimension 2 → (algorithm K.finite.toFinset = true ↔ ContractibleSpace K.realization) :=
  fun ⟨_, computable, correct⟩ =>
    contractibility_is_undecidable ⟨_, computable.partrec, fun K dimension _ => ⟨_, Part.mem_some _, correct K dimension⟩⟩

end TwoRelators
