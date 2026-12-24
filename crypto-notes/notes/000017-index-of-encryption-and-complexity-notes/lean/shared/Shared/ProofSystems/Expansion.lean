import Mathlib
import Shared.ProofSystems.CNF
/-!
# Expansion of a CNF

A set of clauses is a sublist, so a clause that occurs twice counts twice.
-/
namespace ProofSystems
variable {V : Type} [DecidableEq V]

def Clause.vars (C : Clause V) : Finset V := (C.map Prod.fst).toFinset

def CNF.vars (Φ : CNF V) : Finset V := Φ.toFinset.biUnion Clause.vars

/-- The variables that occur in exactly one of the clauses. -/
def CNF.boundary (Φ : CNF V) : Finset V := Φ.vars.filter fun v => Φ.countP (fun C => v ∈ C.vars) = 1

/-- Any `s ≤ r` clauses contain at least `c s` variables. -/
def CNF.Expands (Φ : CNF V) (r c : ℝ) : Prop :=
  ∀ R : CNF V, R.Sublist Φ → (R.length : ℝ) ≤ r → c * R.length ≤ R.vars.card

/-- Any `s ≤ r` clauses have at least `c s` boundary variables. -/
def CNF.BoundaryExpands (Φ : CNF V) (r c : ℝ) : Prop :=
  ∀ R : CNF V, R.Sublist Φ → (R.length : ℝ) ≤ r → c * R.length ≤ R.boundary.card

end ProofSystems
