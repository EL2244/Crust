import DeterminantPCP.Statements
import Shared.Algebra.Fields.Defs
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Theorem 1.1 follows from Theorem 8.2

The string is the table of the function `f : X → F⁴`. For the field with `4 ^ 23` elements, a symbol has 184 bits.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- What Theorem 1.1 says about satisfiable circuits, for any set `L`, alphabet `A`, number of queries `k` and gap `γ`. -/
def HasGap {α : Type} [Coded α] (L : Set α) (A : Type) [Finite A] [Coded A] (k : ℕ) (γ : ℝ) : Prop :=
  ∃ S : α → ConstraintSystem A k, PolyTime S ∧ ∀ x,
    (x ∈ L → ∃ π, ∀ i, ((S x).constraints.item i).Holds π) ∧
    (x ∉ L → ∀ π, γ ≤ (S x).constraints.random.pr fun c => ¬ c.Holds π)

variable {F X A : Type} [Field F] {n : ℕ}

open Classical in
/-- A constraint on a function, read as a constraint on its table. -/
def QuadraticConstraint.onTable (c : QuadraticConstraint F X) (number : X → Fin n) (value : A → Fin 4 → F) :
    Constraint A 11 n where
  place i := number (c.point i)
  allows z := decide (∑ i, (c.Q i).val (value (z i)) = 0)

theorem QuadraticConstraint.holds_onTable (c : QuadraticConstraint F X) (number : X → Fin n) (value : A → Fin 4 → F)
    (π : Fin n → A) : (c.onTable number value).Holds π ↔ c.Holds fun x => value (π (number x)) := by
  simp [Constraint.Holds, onTable, Holds]

theorem hasGap_of_algebraicPCP (pcp : AlgebraicPCP) [Fintype F] [Finite A] [Coded A] {j : ℕ} (hj : 23 ≤ j)
    (hF : Fintype.card F = 4 ^ j) (value : A ≃ (Fin 4 → F)) : HasGap CircuitSAT A 11 (1 / 2 ^ 52) := by
  classical
  letI := Coded.ofFinite F
  obtain ⟨S, e, time, spec⟩ := pcp F j hj hF
  -- The space has polynomially many points, so they can be numbered.
  have few : PBound enc fun C => 2 ^ (S C).dim :=
    (PTime.pbound (n := fun C : BooleanCircuit => poly e (codeLength C)) (by polytime)).of_le fun C =>
      (Nat.pow_le_pow_left Fintype.one_lt_card _).trans (spec C).1.1
  have points : Listed enc fun C => Fin (S C).dim → F := .words (by polytime) few
  obtain ⟨number, number_time, -⟩ := points.exists_equivFin
  refine ⟨fun C => ⟨_, (S C).constraints.last, fun i => ((S C).constraints.item i).onTable (number C) value⟩, ?_,
    fun C => ?_⟩
  · have length := PTime.fintypeCard points
    polytime
  obtain ⟨-, -, -, complete, sound⟩ := spec C
  refine ⟨fun sat => ?_, fun unsat π => ?_⟩
  · obtain ⟨f, -, holds⟩ := complete sat
    exact ⟨fun p => value.symm (f ((number C).symm p)), fun i => by
      simpa [QuadraticConstraint.holds_onTable] using holds i⟩
  · exact (sound unsat fun x => value (π (number C x))).trans_eq <| congrArg (unif _).pr <| funext fun i =>
      propext (((S C).constraints.item i).holds_onTable (number C) value π).not.symm

theorem gapTheorem_of_algebraicPCP (pcp : AlgebraicPCP) : GapTheorem := by
  have gap (j : ℕ) (hj : 23 ≤ j) : HasGap CircuitSAT (Fin (8 * j) → Bool) 11 (1 / 2 ^ 52) := by
    have size := GaloisField.fintype_card 2 (2 * j) (by omega)
    refine hasGap_of_algebraicPCP pcp hj (size.trans (pow_mul ..)) (Fintype.equivOfCardEq ?_)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, size, ← pow_mul]
    congr 1
    omega
  exact gap 23 le_rfl

end DeterminantPCP
