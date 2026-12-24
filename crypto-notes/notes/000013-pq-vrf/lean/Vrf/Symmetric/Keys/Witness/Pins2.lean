import Vrf.Symmetric.Keys.Statement.Calls
/-! # The game on keyed calls, written out -/
namespace Vrf.Symmetric.Keys.Witness
variable {Ω κ X : Type} [AddCommGroup X]

/-- A commitment is ambiguous if its cipher keys differ and two keys give all its values. -/
theorem amb_pin (M : Calls Ω κ X) (E : κ → Equiv.Perm X) (w : Ω) (s : M.S) (y : M.I → X) :
    M.amb E w (s, y) ↔ (M.a w s).Injective ∧ Twice fun k => (fun i => E (M.a w s i) (M.inp k + M.b w s i) + M.out k) = y :=
  Iff.rfl
end Vrf.Symmetric.Keys.Witness
