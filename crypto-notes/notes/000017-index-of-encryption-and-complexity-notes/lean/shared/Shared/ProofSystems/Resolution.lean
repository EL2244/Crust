import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Resolution

The size of a refutation is `lines.length`, and `lines.WidthAtMost w` bounds its width.
-/
namespace ProofSystems.Resolution
variable {V : Type}

/-- A line contains a clause of `Φ`, an earlier line, or the resolvent of two earlier lines on a variable `v`. So weakening is
allowed at every step, and the order of literals and their repetition do not matter. -/
inductive Infers (Φ : CNF V) : List (Clause V) → Clause V → Prop
  | clause {A C} : A ∈ Φ → A ⊆ C → Infers Φ [] C
  | weaken {A C} : A ⊆ C → Infers Φ [A] C
  | resolve {A B C} (v : V) : A ⊆ (v, true) :: C → B ⊆ (v, false) :: C → Infers Φ [A, B] C

/-- A derivation of the empty clause. -/
def Refutation (Φ : CNF V) (lines : CNF V) : Prop := Derivation (Infers Φ) lines ∧ [] ∈ lines

end ProofSystems.Resolution
