import Shared.Quantum.Definitions.Degree

/-! # Reading part of a table, in Mathlib's terms -/

namespace Shared.Quantum
variable {Ω X M : Type} {Y : X → Type}

/-- `f` is a function of the part of the table that lies in `S`. -/
theorem readsOnly_iff_factorsThrough {table : Ω → ∀ x, Y x} {S : Finset X} {f : Ω → M} :
    ReadsOnly table S f ↔ f.FactorsThrough fun ω => S.restrict (table ω) := by
  simp [ReadsOnly, Function.FactorsThrough, funext_iff]

/-- For a function of the table itself, this is `DependsOn`. -/
theorem readsOnly_iff_dependsOn {S : Finset X} {f : (∀ x, Y x) → M} : ReadsOnly (fun H => H) S f ↔ DependsOn f S :=
  Iff.rfl

end Shared.Quantum
