import WordEquations.Statements
import WordEquations.Translation
import WordEquations.Reduction.Computable
import WordEquations.EqualLengths
import WordEquations.OneLetter
import Shared.Complexity.Computability.Diophantine

/-!
# The theorems

A regular system with length constraints can multiply (`definable_product`). Copies of this one gadget impose any
polynomial equation on the lengths, and Hilbert's tenth problem does the rest.
-/

namespace WordEquations

open Complexity

/-- **Theorem 1.2.** The gadget `M` is a fixed finite object, which the algorithm has built in. -/
theorem lengths_can_be_the_zeros_of_any_polynomial : LengthsCanBeTheZerosOfAnyPolynomial := by
  intro α _ _
  obtain ⟨M, multiplies⟩ := definable_product α
  exact ⟨reduction M, computable_reduction M, fun _ f =>
    (reduction_correct multiplies f).imp_left fun strict => strict.1.isRegular⟩

/-- **The theorem of Davis, Putnam, Robinson and Matiyasevich**, whose proof is in the shared library. -/
theorem exists_polynomial_of_rePred {A : Set ℕ} (h : REPred (· ∈ A)) : ∃ (d : ℕ) (f : MvPolynomial (Fin (d + 1)) ℤ),
    ∀ n, n ∈ A ↔ ∃ x : Fin (d + 1) → ℕ, x 0 = n ∧ f.eval (fun i => (x i : ℤ)) = 0 :=
  isDiophantine_iff.1 (rePred_iff_isEnumerable.1 h).isDiophantine

/-- Apply the reduction to that polynomial. -/
theorem exists_firstLengths_eq (α : Type) [Nontrivial α] {A : Set ℕ} (enumerable : REPred (· ∈ A)) :
    ∃ I : ConstrainedEquation α, I.IsStrictlyRegular ∧ 0 ∈ I.equation.variables ∧ I.firstLengths = A := by
  obtain ⟨d, f, mem_iff⟩ := exists_polynomial_of_rePred enumerable
  obtain ⟨M, multiplies⟩ := definable_product α
  obtain ⟨regular, occurs, lengths⟩ := reduction_correct multiplies f
  refine ⟨_, regular, occurs 0 (by omega), Set.ext fun n => ?_⟩
  simp only [mem_iff, ← lengths]
  exact ⟨fun ⟨σ, solves, first⟩ => ⟨fun i => (σ i).length, first, σ, solves, fun _ => rfl⟩,
    fun ⟨_, first, σ, solves, same⟩ => ⟨σ, solves, (same 0).trans first⟩⟩

theorem lengths_can_be_any_enumerable_set : LengthsCanBeAnyEnumerableSet := fun α _ _ enumerable =>
  (exists_firstLengths_eq α enumerable).imp fun _ h => h.imp_left fun strict => strict.1.isRegular

/-- Take the set of the numbers of the programs that halt. -/
theorem exists_undecidable_firstLengths (α : Type) [Nontrivial α] : ∃ I : ConstrainedEquation α,
    I.IsStrictlyRegular ∧ 0 ∈ I.equation.variables ∧ ¬ComputablePred (· ∈ I.firstLengths) := by
  obtain ⟨I, regular, occurs, halting⟩ := exists_firstLengths_eq α
    (A := {n | ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom})
    ((ComputablePred.halting_problem_re 0).comp (.ofNat _))
  exact ⟨I, regular, occurs, fun decidable => ComputablePred.halting_problem 0
    (decidable.computable_of_manyOneReducible ⟨_, .encode, by simp [halting]⟩)⟩

theorem one_fixed_equation_is_undecidable : OneFixedEquationIsUndecidable := fun α _ =>
  (exists_undecidable_firstLengths α).imp fun _ h => h.imp_left fun strict => strict.1.isRegular

/-- Add the constraint |X₀| = n to the fixed equation. -/
theorem strictly_regular_equations_are_undecidable : StrictlyRegularEquationsAreUndecidable := by
  intro α _ _ decidable
  obtain ⟨I, strict, occurs, undecidable⟩ := exists_undecidable_firstLengths α
  let withLength (n : ℕ) : ConstrainedEquation α := ⟨I.equation, I.constraints ++ [⟨[(1, 0)], -n⟩]⟩
  have computable : Computable withLength := by
    obtain ⟨_, _⟩ := exists_computablyCoded α
    exact TuringComputable.computable (by unfold withLength; computable)
  have keeps (n : ℕ) : (withLength n).IsStrictlyRegular :=
    ⟨strict.1, List.forall_mem_append.2 ⟨strict.2, by simpa using occurs⟩⟩
  refine undecidable ((computablePred_of_promise decidable computable keeps).of_eq fun n => exists_congr fun σ => ?_)
  simp only [ConstrainedEquation.IsSolution, withLength, List.forall_mem_append, and_assoc]
  simp [add_neg_eq_zero]

/-- **Theorem 1.1.** -/
theorem regular_equations_are_undecidable : RegularEquationsAreUndecidable := fun α _ _ decidable =>
  strictly_regular_equations_are_undecidable α (decidable.mono fun _ strict => strict.1.isRegular)

theorem equal_length_systems_are_undecidable : EqualLengthSystemsAreUndecidable := by
  intro α _ _ decidable
  obtain ⟨a, _⟩ := exists_pair_ne α
  refine regular_equations_are_undecidable α (ComputablePred.computablePredOn ?_ _)
  exact decidable.computable_of_manyOneReducible ⟨_, computable_toEqualLengths a, solvable_iff_toEqualLengths a⟩

theorem one_letter_is_decidable : OneLetterIsDecidable :=
  computablePred_integerProgramming.computable_of_manyOneReducible
    ⟨_, computable_integerProgram, solvable_iff_integerProgram⟩

end WordEquations
