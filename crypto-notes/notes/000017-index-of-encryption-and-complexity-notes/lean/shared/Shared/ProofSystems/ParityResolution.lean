import Shared.ProofSystems.CNF
import Shared.ProofSystems.Derivation
/-!
# Resolution over parities

The system Res(⊕) of Itsykson and Sokolov, with the semantic rule. The size of a refutation is `lines.length`.
-/
namespace ProofSystems
variable {V : Type}

/-- The sum modulo 2 of the listed variables at `x`. -/
def parity (x : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => x v ^^ parity x vs

/-- The equation `(vs, b)` says that the variables `vs` add up to `b` modulo 2. -/
abbrev LinearEquation (V : Type) := List V × Bool

/-- A disjunction of linear equations. -/
abbrev LinearClause (V : Type) := List (LinearEquation V)

def LinearClause.Holds (C : LinearClause V) (x : V → Bool) : Prop := ∃ e ∈ C, parity x e.1 = e.2

/-- A literal is an equation in one variable. -/
def Clause.toLinear (C : Clause V) : LinearClause V := C.map fun l => ([l.1], l.2)

def CNF.toLinear (Φ : CNF V) : List (LinearClause V) := Φ.map Clause.toLinear

namespace ParityResolution

/-- A line belongs to `Φ`, or is true wherever two premises are true. The premises may be equal. -/
inductive Infers (Φ : List (LinearClause V)) : List (LinearClause V) → LinearClause V → Prop
  | clause {C} : C ∈ Φ → Infers Φ [] C
  | implied {A B C : LinearClause V} : (∀ x, A.Holds x → B.Holds x → C.Holds x) → Infers Φ [A, B] C

/-- A derivation of the empty clause. For a CNF `Φ`, write `Refutation Φ.toLinear lines`. -/
def Refutation (Φ lines : List (LinearClause V)) : Prop := Derivation (Infers Φ) lines ∧ [] ∈ lines

end ParityResolution
end ProofSystems
