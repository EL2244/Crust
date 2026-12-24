import Vrf.Math.F320
/-! The polynomial in Mathlib's terms, and the fields. -/
namespace Vrf.Math.Witness
open Polynomial

theorem irreducible_320 : Irreducible (X ^ 320 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  have := poly_320 ▸ irreducible_m320
  unfold f320 at this; exact this
/-- F320 is the quotient by that polynomial. -/
theorem field_320 : f320 = X ^ 320 + X ^ 4 + X ^ 3 + X + 1 ∧ IsField (AdjoinRoot f320) ∧ Nat.card (AdjoinRoot f320) = 2 ^ 320 :=
  ⟨by unfold f320; rfl, Field.toIsField _, Nat.card_eq_fintype_card.trans F320.card⟩
/-- Words of 128 bits, and the product 0x57·0x83 = 0xc1 of FIPS 197 on words of 8 bits. -/
theorem field_words : IsField (Gf 128) ∧ Nat.card (Gf 128) = 2 ^ 128 ∧ (1 + 1 : Gf 128) = 0 ∧
    (Gf.ofWord 0x57 * Gf.ofWord 0x83 : Gf 8).word = 0xc1 :=
  ⟨Field.toIsField _, Nat.card_eq_fintype_card.trans Gf.card, Gf.add_self 1, by decide +kernel⟩
end Vrf.Math.Witness
