import Shared.Quantum.Definitions.States

/-! # The degree of a function of a table

Each `ω` determines a table, whose entry at the position `x` is `table ω x`. For a function of the table itself, take
`fun H => H`. For a function of a permutation, take `fun π => ⇑π`. -/

namespace Shared.Quantum
variable {Ω X M : Type} {Y : X → Type}

/-- `f` depends only on the entries at the positions in `S`. -/
def ReadsOnly (table : Ω → ∀ x, Y x) (S : Finset X) (f : Ω → M) : Prop :=
  ∀ ω ω', (∀ x ∈ S, table ω x = table ω' x) → f ω = f ω'

/-- `f` has degree at most `d`: it is a sum of functions that depend on at most `d` entries each. -/
inductive DegreeIn [AddCommMonoid M] (table : Ω → ∀ x, Y x) (d : ℕ) : (Ω → M) → Prop
  | reads {f : Ω → M} (S : Finset X) : S.card ≤ d → ReadsOnly table S f → DegreeIn table d f
  | add {f g : Ω → M} : DegreeIn table d f → DegreeIn table d g → DegreeIn table d fun ω => f ω + g ω

end Shared.Quantum
