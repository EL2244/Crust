import OneQuantumParty.Definitions.Protocols

/-!
# Oracles that are derived from the random table

In the black-box separation the parties do not query the random table itself, but a function each of whose values is
computed from one entry of it. The proof of the attack covers this case at no extra cost, so we carry it along.
-/

namespace OneQuantumParty
variable {X Y X' Y' : Type}

/-- A query at `x` is answered from the entry at `point x`. -/
structure Access (X Y X' Y' : Type) where
  point : X' → X
  value : X' → Y → Y'

/-- The parties' oracle when the table is `H`. -/
def Access.oracle (o : Access X Y X' Y') (H : X → Y) : X' → Y' := fun x => o.value x (H (o.point x))

/-- The parties query the table itself. -/
def Access.direct : Access X Y X Y := ⟨id, fun _ y => y⟩

end OneQuantumParty
