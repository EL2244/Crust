import Mathlib
import Shared.ProofSystems.CNF
/-!
# The clause that rules out one value of a string
-/
namespace DenseCNF
open ProofSystems
variable {V : Type} {ℓ : ℕ} {p : Fin ℓ → V} {q : Fin ℓ → Bool} {A B : Clause V} {x : V → Bool}

/-- The paper's `[p ≠ q]`: the variables `p` do not spell the string `q`. -/
def differs (p : Fin ℓ → V) (q : Fin ℓ → Bool) : Clause V := List.ofFn fun j => (p j, !q j)

theorem holds_differs : (differs p q).Holds x ↔ (fun j => x (p j)) ≠ q := by
  simp only [Clause.Holds, differs, List.mem_ofFn, exists_exists_eq_and, Function.ne_iff, Bool.eq_not]

theorem holds_append : Clause.Holds (A ++ B) x ↔ A.Holds x ∨ B.Holds x := by
  simp only [Clause.Holds, List.mem_append, or_and_right, exists_or]

theorem holds_differs_append : (differs p q ++ A).Holds x ↔ (fun j => x (p j)) = q → A.Holds x := by
  rw [holds_append, holds_differs, imp_iff_not_or]

end DenseCNF
