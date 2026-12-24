import WordEquations.Background.Computability
import WordEquations.Background.Tables
import Shared.Complexity.Computability.Search

/-!
# An algorithm can search for a solution

This is not part of the proof. It tests the numbering of the instances: an algorithm can read an instance from its
number, try all substitutions in turn, and halt if one of them is a solution.
-/

namespace WordEquations

open Complexity

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- A projection of an enumerable relation is enumerable. -/
theorem rePred_exists [Inhabited β] {q : α → β → Prop} (h : REPred fun p : α × β => q p.1 p.2) :
    REPred fun a => ∃ b, q a b := by
  obtain ⟨_, _⟩ := exists_computablyCoded α
  obtain ⟨_, _⟩ := exists_computablyCoded β
  have : Listable β := ⟨_, (Computable.decode.option_getD (.const default)).turingComputable,
    Encodable.surjective_decode_getD β default⟩
  exact rePred_iff_isEnumerable.2 (rePred_iff_isEnumerable.1 h).exists

/-- An algorithm can search for a solution in which X₀ has a given length. -/
theorem rePred_mem_firstLengths : REPred fun p : ConstrainedEquation α × ℕ => p.2 ∈ p.1.firstLengths := by
  let Passes (p : ConstrainedEquation α × ℕ) (l : List (List α)) :=
    p.1.IsSolution (fun i => l.getD i []) ∧ (l.getD 0 []).length = p.2
  have check : ComputablePred fun q : _ × _ => Passes q.1 q.2 := by
    obtain ⟨_, _⟩ := exists_computablyCoded α
    refine computablePred_iff_isDecidable.2 ?_
    unfold Passes ConstrainedEquation.IsSolution WordEquation.IsSolution substitute AffineForm.eval
    computable
  refine (rePred_exists check.to_re).of_eq fun (I, n) => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, ?_⟩
  rintro ⟨σ, ⟨solves, satisfies⟩, length⟩
  let used := 0 :: I.equation.variables ++ I.constraints.flatMap fun f => f.terms.map fun t => t.2
  obtain ⟨l, agree⟩ : ∃ l : List (List α), ∀ i ∈ used, l.getD i [] = σ i := ⟨_, fun _ => getD_table σ []⟩
  simp only [used, WordEquation.variables, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap,
    List.forall_mem_map] at agree
  obtain ⟨⟨first, left, right⟩, constrained⟩ := agree
  exact ⟨l, ⟨((substitute_congr left).trans solves).trans (substitute_congr right).symm,
    fun f hf => (AffineForm.eval_congr fun t ht => by simp only [constrained f hf t ht]).trans (satisfies f hf)⟩,
    first ▸ length⟩

/-- The possible lengths of a variable form an enumerable set, so no other sets arise than those of the theorem. -/
theorem rePred_firstLengths (I : ConstrainedEquation α) : REPred (· ∈ I.firstLengths) :=
  rePred_mem_firstLengths.comp ((Computable.const I).pair .id)

/-- The solvable instances are enumerable. -/
theorem rePred_solvable : REPred fun I : ConstrainedEquation α => ∃ σ, I.IsSolution σ :=
  (rePred_exists (q := fun (I : ConstrainedEquation α) n => n ∈ I.firstLengths) rePred_mem_firstLengths).of_eq
    fun _ => ⟨fun ⟨_, σ, h, _⟩ => ⟨σ, h⟩, fun ⟨σ, h⟩ => ⟨_, σ, h, rfl⟩⟩

/-- The same holds for systems whose constraints equate two lengths. -/
theorem rePred_solvable_equalLengths : REPred fun I : EqualLengthSystem α => ∃ σ, I.IsSolution σ := by
  have check : ComputablePred fun q : EqualLengthSystem α × List (List α) => q.1.IsSolution fun i => q.2.getD i [] := by
    obtain ⟨_, _⟩ := exists_computablyCoded α
    refine computablePred_iff_isDecidable.2 ?_
    unfold EqualLengthSystem.IsSolution WordEquation.IsSolution substitute
    computable
  refine (rePred_exists (q := fun (I : EqualLengthSystem α) (l : List (List α)) => I.IsSolution fun i => l.getD i [])
    check.to_re).of_eq fun I => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, ?_⟩
  rintro ⟨σ, solves, equal⟩
  let used := (I.equations.flatMap fun E => E.variables) ++ I.equalLengths.flatMap fun p => [p.1, p.2]
  obtain ⟨l, agree⟩ : ∃ l : List (List α), ∀ i ∈ used, l.getD i [] = σ i := ⟨_, fun _ => getD_table σ []⟩
  simp only [used, WordEquation.variables, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap]
    at agree
  exact ⟨l, fun E hE => ((substitute_congr (agree.1 E hE).1).trans (solves E hE)).trans
    (substitute_congr (agree.1 E hE).2).symm,
    fun p hp => by simp only [(agree.2 p hp).1, (agree.2 p hp).2.1, equal p hp]⟩

end WordEquations
