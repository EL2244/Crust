import WhiteBox.Leakage
import WhiteBox.Statements.Sanity

/-! # The first two requirements on a generator can be met, and do not imply the third -/

namespace WhiteBox
open Complexity Cryptography

/-- One table of two one-bit entries, in a wide block. -/
def oneTable (t : ℕ) : Params where
  n := 2 + 2 * t
  L := 1
  a := 1
  b := 1
  n' := 2 + 2 * t
  op _ := .xor 1
  positive := by decide
  fits := by omega

theorem oneTable_isEfficient : Params.IsEfficient oneTable :=
  ⟨PTime.polyTime (by simp only [oneTable]; ptime),
    efficient_iff.2 (PTime.of_finite fun x : Fin 1 × Str 1 × Str 1 => (x.2.1 + x.2.2, x.2.1 - x.2.2, x.2.2 - x.2.1))⟩

theorem unbreakability_is_not_automatic : UnbreakabilityIsNotAutomatic :=
  let ⟨G, exact, uniform, _, breakable⟩ :=
    hiding_among_equivalent_keys oneTable oneTable_isEfficient fun _ => ⟨fun _ => rfl, rfl, le_rfl⟩
  ⟨_, G, exact, uniform, fun s => ⟨(breakable s).1, fun secure => secure.unbreakable.elim (breakable s).2⟩⟩

end WhiteBox
