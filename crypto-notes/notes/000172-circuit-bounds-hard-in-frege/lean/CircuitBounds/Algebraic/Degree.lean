import CircuitBounds.Seeded.Circuits
/-!
# Degree in the gates of a set

Only the nodes in a set `B` have to be hidden among decoys, and only their variables count towards the degree of a monomial.
-/
namespace CircuitBounds.Algebraic
variable {n : ℕ} (U : SeededCircuit n) (B : Finset (Fin U.size))

/-- Every gate that reads a member of `B` is in `B`. -/
def ContainsReaders : Prop := ∀ g i a, U.circuit.arg g i = .gate a → a ∈ B → g ∈ B

/-- The condition `P` depends on fewer than `d` variables of nodes in `B`, and on any number of other variables. -/
def DegreeBelow (d : ℕ) (P : (U.Var → Bool) → Prop) : Prop :=
  ∃ S : Finset U.Var, S.card < d ∧ DependsOn P {v | v ∈ S ∨ v.2 ∉ B}

end CircuitBounds.Algebraic
