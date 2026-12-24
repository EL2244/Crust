import Foundations.Bits.Field
import ManyRounds.Definitions.Cipher

/-! # Binary fields as spaces of bit strings -/

noncomputable section
namespace ManyRounds.BinaryField
open Pke

variable {u : ℕ} (K : BinaryField u)

theorem nonempty (pos : u ≠ 0) : Nonempty (BinaryField u) :=
  let ⟨K, _, _, ⟨write⟩⟩ := exists_field_addEquiv pos
  ⟨⟨K, write⟩⟩

instance : Fintype K := .ofFinite K

instance : Bits K := ⟨Fin u, fun i x => K.write x i⟩

instance : LinearBits K where
  inj := K.write.injective
  surj := K.write.surjective
  bit_add i x y := congrFun (K.write.map_add x y) i

theorem len_eq : len K = u := Nat.card_fin u

theorem card : Fintype.card K = 2 ^ u := by rw [card_eq_two_pow_len, len_eq]

instance : CharP K 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (one_add_one_eq_two.symm.trans (LinearBits.add_self 1))

theorem exists_bit_one : ∃ i : Idx K, bit i (1 : K) = 1 := BinField.exists_bit_one ⟨K, K.len_eq⟩

end ManyRounds.BinaryField
