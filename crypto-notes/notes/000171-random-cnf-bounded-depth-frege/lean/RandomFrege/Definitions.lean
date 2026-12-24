import Mathlib
import Shared.ProofSystems.FregeDepth
import Shared.ProofSystems.RandomCNF
import Shared.ProofSystems.Expansion
/-!
# Definitions

CNFs, random CNFs, Frege systems and their refutations are those of the shared library. The paper's depth of a formula
is `Formula.alternations`: the number of layers of ∧ and ∨ once the negations have been moved to the variables.

Variables are natural numbers, so that a refutation is free to use variables that do not occur in the CNF.
-/
namespace RandomFrege
open ProofSystems ProofSystems.Frege

/-- The lines are a refutation of `Φ` in the Frege system `F`, and each has depth at most `d`. -/
def RefutesInDepth (F : System) (d : ℕ) (Φ : CNF ℕ) (lines : List (Formula ℕ)) : Prop :=
  F.Refutation Φ lines ∧ ∀ A ∈ lines, A.alternations ≤ d

/-- A CNF in the variables `0, …, n - 1`, with these read as natural numbers. -/
def overNat {n : ℕ} (Φ : CNF (Fin n)) : CNF ℕ := Φ.map fun C => C.map fun l => (l.1.val, l.2)

/-- Every clause consists of `k` literals on distinct variables. -/
def Width (Φ : CNF ℕ) (k : ℕ) : Prop := ∀ C ∈ Φ, C.length = k ∧ C.vars.card = k

/-- (Overlap): any two distinct clauses have at most `q` variables in common. (A clause is a list, so a clause that is
repeated should be repeated in the same order. A refutation may use a clause in any order.) -/
def Overlap (Φ : CNF ℕ) (q : ℕ) : Prop := ∀ C ∈ Φ, ∀ D ∈ Φ, C ≠ D → (C.vars ∩ D.vars).card ≤ q

/-- (Degree): every variable occurs in at most `Δ` clauses. -/
def Degree (Φ : CNF ℕ) (Δ : ℝ) : Prop := ∀ v, (Φ.toFinset.filter fun C => v ∈ C.vars).card ≤ Δ

end RandomFrege
