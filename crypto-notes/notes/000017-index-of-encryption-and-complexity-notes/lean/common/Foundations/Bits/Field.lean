import Foundations.Bits.Basic
import Foundations.Math.FiniteField

/-! Fields of characteristic two with elements represented by bit strings. -/

noncomputable section

namespace Pke

/-- A field of order `2 ^ h` whose elements are represented by strings of `h` bits. -/
structure BinField (h : ℕ) : Type 1 where
  carrier : Type
  [field : Field carrier] [bits : Bits carrier] [lin : LinearBits carrier] [fin : Fintype carrier]
  len_eq : len carrier = h

instance {h : ℕ} : CoeSort (BinField h) Type := ⟨BinField.carrier⟩
attribute [instance] BinField.field BinField.bits BinField.lin BinField.fin

theorem exists_binField {h : ℕ} (pos : 1 ≤ h) : Nonempty (BinField h) := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := exists_field_addEquiv (Nat.ne_zero_of_lt pos)
  let : Bits K := ⟨Fin h, fun i x => e x i⟩
  have : LinearBits K :=
    { inj := e.injective, bit_add := fun i x y => congrFun (map_add e x y) i, surj := e.surjective }
  exact ⟨⟨K, Nat.card_fin h⟩⟩

theorem BinField.card {h : ℕ} (K : BinField h) : Fintype.card K = 2 ^ h := by
  rw [card_eq_two_pow_len, K.len_eq]

instance {h : ℕ} (K : BinField h) : CharP K 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (one_add_one_eq_two.symm.trans (LinearBits.add_self 1))

theorem BinField.exists_bit_one {h : ℕ} (K : BinField h) : ∃ i : Idx K, bit i (1 : K) = 1 := by
  by_contra! none
  exact one_ne_zero (α := K) (Faithful.inj (funext fun i =>
    ((F2.eq_zero_or_one _).resolve_right (none i)).trans (bit_zero i).symm))

end Pke
