import WordEquations.Main
import WordEquations.Enumerable
import WordEquations.Examples

/-!
# Tests of the statements

These are not part of the proof. They restate the main theorem in Mathlib's terms alone, show where it fails, and work
small instances of the definitions in the statements.
-/

namespace WordEquations

open Complexity

/-! ## The main theorem -/

/-- Theorem 1.1 for two letters, with every definition written out. An instance consists of two lists of letters and
variables and a list of affine forms, and the algorithm has to answer only if no variable occurs twice on one side. -/
theorem undecidable_over_two_letters :
    ¬∃ F : (List (Bool ⊕ ℕ) × List (Bool ⊕ ℕ)) × List (List (ℤ × ℕ) × ℤ) →. Bool, Partrec F ∧
      ∀ left right constraints, (∀ n, left.countP (· = .inr n) ≤ 1 ∧ right.countP (· = .inr n) ≤ 1) →
        ∃ answer ∈ F ((left, right), constraints), answer = true ↔ ∃ σ : ℕ → List Bool,
          left.flatMap (Sum.elim (fun a => [a]) σ) = right.flatMap (Sum.elim (fun a => [a]) σ) ∧
          ∀ f ∈ constraints, (f.1.map fun t => t.1 * ((σ t.2).length : ℤ)).sum + f.2 = 0 := by
  classical
  rintro ⟨F, partrec, answers⟩
  let plain (I : ConstrainedEquation Bool) :=
    ((I.equation.left, I.equation.right), I.constraints.map fun f => (f.terms, f.const))
  have computable : Computable plain := TuringComputable.computable (by unfold plain; computable)
  have count (E : Pattern Bool) (n) : E.countP (· = .inr n) = (occurrences E).count n := by
    induction E with
    | nil => rfl
    | cons s E ih => cases s <;> simp [List.countP_cons, List.count_cons, ih]
  have value (σ : ℕ → List Bool) (E) : substitute σ E = E.flatMap (Sum.elim (fun a => [a]) σ) :=
    List.flatMap_congr fun s _ => by cases s <;> rfl
  refine regular_equations_are_undecidable Bool ⟨fun I => F (plain I), partrec.comp computable, fun ⟨I, regular⟩ => ?_⟩
  obtain ⟨answer, returns, correct⟩ := answers _ _ (plain I).2 fun n =>
    ⟨count .. ▸ List.nodup_iff_count_le_one.1 regular.1 n, count .. ▸ List.nodup_iff_count_le_one.1 regular.2 n⟩
  convert returns using 1
  rw [Bool.eq_iff_iff, correct, decide_eq_true_eq]
  simp only [plain, ConstrainedEquation.IsSolution, WordEquation.IsSolution, value, List.forall_mem_map]
  rfl

/-- The conclusion of Theorem 1.1 fails over one letter, so deciding under a promise is not impossible outright. -/
theorem decidable_over_one_letter :
    ComputablePredOn {I : ConstrainedEquation Unit | I.equation.IsRegular} fun I => ∃ σ, I.IsSolution σ :=
  one_letter_is_decidable.computablePredOn _

/-! ## Polynomials -/

/-- The set of terms determines the polynomial. -/
theorem termsOf_injective {d : ℕ} : Function.Injective (termsOf (d := d)) := by
  have coeff {f g : MvPolynomial (Fin d) ℤ} (h : termsOf f = termsOf g) {s} (hs : s ∈ f.support) :
      f.coeff s = g.coeff s := by
    have term : (f.coeff s, List.ofFn s) ∈ termsOf f := Finset.mem_image_of_mem _ hs
    obtain ⟨t, _, same⟩ := Finset.mem_image.1 (show _ ∈ termsOf g from h ▸ term)
    obtain ⟨coefficient, exponents⟩ := Prod.mk.inj same
    obtain rfl : t = s := DFunLike.coe_injective (List.ofFn_injective exponents)
    exact coefficient.symm
  intro f g h
  ext s
  by_cases hf : s ∈ f.support
  · exact coeff h hf
  · by_cases hg : s ∈ g.support
    · exact (coeff h.symm hg).symm
    · rw [MvPolynomial.notMem_support_iff.1 hf, MvPolynomial.notMem_support_iff.1 hg]

/-- The number of the set of terms can be computed from any list of the terms, so it holds no other information. -/
theorem computable_terms : Computable fun l : List (ℤ × List ℕ) => l.toFinset :=
  TuringComputable.computable (by computable)

/-- An arithmetic system defines only enumerable sets, so Definition 5.1 does not admit every relation. -/
theorem Arithmetic.rePred {A : Set ℕ} (h : Arithmetic fun ξ : Fin 1 → ℕ => ξ 0 ∈ A) : REPred (· ∈ A) := by
  obtain ⟨G, defines⟩ := h.definable Bool
  refine (rePred_firstLengths G.toEquation).of_eq fun n => .trans ?_ (defines.lengths_toEquation fun _ => n)
  simp [ConstrainedEquation.firstLengths]

/-! ## Small instances -/

/-- In abX = Xab the variable occurs once on each side. In X = Y it does not, although this equation is regular, and the
constraint |X| = 2|Y| + 1 on abX = Xab mentions a variable that is not in the equation. -/
theorem strictly_regular_examples :
    ConstrainedEquation.IsStrictlyRegular ⟨opening, [⟨[(1, 0)], -2⟩]⟩ ∧
    ¬(⟨[var 0], [var 1]⟩ : WordEquation Char).IsStrictlyRegular ∧
    ¬ConstrainedEquation.IsStrictlyRegular ⟨opening, [⟨[(-1, 0), (2, 1)], 1⟩]⟩ := by
  unfold ConstrainedEquation.IsStrictlyRegular WordEquation.IsStrictlyRegular
  decide

/-- The possible lengths of X in abX = Xab are the even numbers. -/
theorem firstLengths_opening : ConstrainedEquation.firstLengths ⟨opening, []⟩ = {n | 2 ∣ n} := by
  ext n
  simp only [ConstrainedEquation.firstLengths, ConstrainedEquation.IsSolution, opening_solutions, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, ⟨⟨k, hk⟩, _⟩, rfl⟩
    exact ⟨k, by simp [hk, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨fun _ => (List.replicate k ['a', 'b']).flatten, ⟨⟨k, rfl⟩, by simp⟩, by simp [mul_comm]⟩

/-- The system X = a, Y = Z is solvable with |X| = |Y|, and X = a, Y = ab is solvable, but not with this constraint. -/
theorem equal_length_examples :
    (∃ σ, EqualLengthSystem.IsSolution ⟨[⟨[var 0], [letter 'a']⟩, ⟨[var 1], [var 2]⟩], [(0, 1)]⟩ σ) ∧
    (∃ σ, EqualLengthSystem.IsSolution ⟨[⟨[var 0], [letter 'a']⟩, ⟨[var 1], [letter 'a', letter 'b']⟩], []⟩ σ) ∧
    ¬∃ σ, EqualLengthSystem.IsSolution
      ⟨[⟨[var 0], [letter 'a']⟩, ⟨[var 1], [letter 'a', letter 'b']⟩], [(0, 1)]⟩ σ := by
  simp only [EqualLengthSystem.IsSolution, WordEquation.IsSolution, List.forall_mem_cons, substitute_var,
    substitute_letter, substitute_nil, List.append_nil]
  refine ⟨⟨fun _ => ['a'], by simp⟩, ⟨fun n => if n = 0 then ['a'] else ['a', 'b'], by simp⟩, ?_⟩
  rintro ⟨σ, ⟨h₀, h₁, _⟩, same, _⟩
  simp [h₀, h₁] at same

end WordEquations
