import LinearLength.Definitions.Scheme
import Shared.Complexity.Bits.Basic

/-! # The bits of a field element -/

noncomputable section

namespace LinearLength.GF
open Complexity

variable {n : ℕ}

/-- Every string of bits is one field element, and addition acts on each bit separately. -/
instance : LinearBits (GF n) where
  inj := (Module.finBasis F2 (GF n)).equivFun.injective
  bit_add t x y := congrFun (map_add (Module.finBasis F2 (GF n)).equivFun x y) t
  surj := (Module.finBasis F2 (GF n)).equivFun.surjective

instance : Coded (Idx (GF n)) := inferInstanceAs (Coded (Fin _))

theorem len_eq (hn : n ≠ 0) : len (GF n) = n := (Nat.card_fin _).trans (GaloisField.finrank 2 hn)

theorem le_len : n ≤ len (GF n) := by
  obtain rfl | hn := eq_or_ne n 0
  exacts [Nat.zero_le _, (len_eq hn).ge]

theorem card_eq (hn : n ≠ 0) : Fintype.card (GF n) = 2 ^ n := GaloisField.fintype_card 2 n hn

/-- For `n = 0`, Mathlib's `GaloisField` is the field with two elements. -/
theorem card_zero : Fintype.card (GF 0) = 2 := by
  have degree_one {K : Type} [Field K] (f : Polynomial K) (splits : f.Splits) : Module.finrank K f.SplittingField = 1 :=
    Subalgebra.bot_eq_top_iff_finrank_eq_one.1 ((Polynomial.IsSplittingField.splits_iff _ f).1 splits).symm
  have degree : Module.finrank F2 (GF 0) = 1 := degree_one _ (by simp)
  rw [Module.card_eq_pow_finrank (K := F2), degree, ZMod.card, pow_one]

theorem two_pow_le_card : 2 ^ n ≤ Fintype.card (GF n) :=
  card_eq_two_pow_len (α := GF n) ▸ Nat.pow_le_pow_right two_pos le_len

end LinearLength.GF
