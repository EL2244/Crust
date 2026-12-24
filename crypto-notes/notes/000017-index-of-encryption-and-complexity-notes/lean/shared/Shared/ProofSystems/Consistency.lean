import Shared.ProofSystems.CNF
/-!
# Local consistency

An examiner asks for the values of variables and remembers at most `t` answers. A CNF is `t`-consistent if she can be
answered so that what she remembers never falsifies a clause (Atserias and Dalmau).
-/
namespace ProofSystems
variable {V : Type}

/-- A partial assignment, as the list of the literals that it makes true. -/
abbrev PartialAssignment (V : Type) := List (Literal V)

def PartialAssignment.Falsifies (π : PartialAssignment V) (C : Clause V) : Prop := ∀ l ∈ C, (l.1, !l.2) ∈ π

/-- The family `H` of partial assignments is a winning strategy in the existential `t`-pebble game on `Φ`. -/
structure CNF.Strategy (Φ : CNF V) (t : Nat) (H : PartialAssignment V → Prop) : Prop where
  empty : H []
  one_value : ∀ π, H π → ∀ v, ¬((v, true) ∈ π ∧ (v, false) ∈ π)
  forget : ∀ π π', H π → π' ⊆ π → H π'
  extend : ∀ π, H π → π.length < t → ∀ v, ∃ b, H ((v, b) :: π)
  safe : ∀ π, H π → ∀ C ∈ Φ, ¬π.Falsifies C

def CNF.Consistent (Φ : CNF V) (t : Nat) : Prop := ∃ H, Φ.Strategy t H

end ProofSystems
