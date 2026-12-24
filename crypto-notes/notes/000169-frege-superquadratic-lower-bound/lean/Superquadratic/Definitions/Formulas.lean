import Mathlib
import Shared.ProofSystems.Frege
import Shared.Complexity.Definitions.Encoding
/-!
# 3-DNFs, nesting, and formulas as data

Formulas, their size, Frege systems and proofs (Section 6) are those of `Shared.ProofSystems.Frege`. This file adds the
few notions that Theorem 1.1 needs besides.
-/
namespace Superquadratic
open ProofSystems.Frege Complexity
variable {V : Type}

/-- A formula that is not a conjunction is its own only conjunct. -/
def conjuncts : Formula V → List (Formula V)
  | .and A B => conjuncts A ++ conjuncts B
  | A => [A]

/-- A formula read as a disjunction of conjunctions, with the parentheses forgotten. Two DNFs have the same terms
exactly if they differ only in their parentheses. -/
def terms (A : Formula V) : List (List (Formula V)) := A.disjuncts.map conjuncts

/-- A disjunction of conjunctions of at most three literals. -/
def Is3DNF (A : Formula V) : Prop := ∀ t ∈ terms A, t.length ≤ 3 ∧ ∀ B ∈ t, ∃ l, B = .literal l

/-- The largest number of connectives on a path from the root to a leaf. -/
def nesting : Formula V → ℕ
  | .var _ | .const _ => 0
  | .not A => nesting A + 1
  | .and A B | .or A B | .imp A B => max (nesting A) (nesting B) + 1

/-- A Turing machine writes a formula as its syntax tree. -/
def code [Coded V] : Formula V → Tree
  | .var v => enc (0, v)
  | .const c => enc (1, c)
  | .not A => enc (2, code A)
  | .and A B => enc (3, code A, code B)
  | .or A B => enc (4, code A, code B)
  | .imp A B => enc (5, code A, code B)

instance [Coded V] : Coded (Formula V) where
  enc := code
  enc_injective A B h := by
    have pair {α β : Type} [Coded α] [Coded β] (x : α) (y : β) : enc (x, y) = .node (enc x) (enc y) := rfl
    induction A generalizing B <;> cases B <;> simp [code, pair, enc_injective.eq_iff] at h <;> grind

end Superquadratic
