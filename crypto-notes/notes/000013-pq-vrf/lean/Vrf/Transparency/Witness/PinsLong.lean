import Vrf.Transparency.Main.AsconNets
import Vrf.Transparency.Main.Ideal
/-! # The maps of the bounds for an ideal permutation are those of the circuits' cipher -/
noncomputable section
namespace Vrf.Transparency.Witness
open Vrf.Math Nets F320
/-- With 136-bit keys, E is the keyed permutation at the maps of `AsconSized`. -/
theorem long_keyed (k : KeyBit true → ZMod 2) (h : F320) : lanes (E k h) =
    Ideal.keyed Ideal.inLong (Ideal.outShort.comp (.fst _ _)) Ascon.P ((word k 0, word k 1), fun j => k ⟨128 + j, by have := j.2; simp; omega⟩) (lanes h) := by
  have a : keyIn k = Ideal.inLong ((word k 0, word k 1), fun j => k ⟨128 + j, by have := j.2; simp; omega⟩) := by
    funext i j; fin_cases i <;> simp [keyIn, Ideal.inLong]
    by_cases c : j.val < 8
    · rw [dif_pos c, word, dif_pos (by simp; omega)]
    · rw [dif_neg c, word, dif_neg (by simp; omega)]
  have b : keyOut k = Ascon.put 3 (word k 0, word k 1) := by funext i; fin_cases i <;> rfl
  simp [E, Ideal.keyed, a, b, Ideal.outShort]
end Vrf.Transparency.Witness
