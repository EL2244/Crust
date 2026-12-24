import Mathlib

/-! # The size of a finite field, as the base of logarithms -/

namespace PartitionRank

variable (K : Type) [Field K] [Fintype K]

theorem one_lt_card : (1 : ℝ) < Fintype.card K := mod_cast Fintype.one_lt_card

theorem card_pos : (0 : ℝ) < Fintype.card K := one_pos.trans (one_lt_card K)

/-- The logarithm of the size of a space is its dimension. -/
theorem logb_card (M : Type) [AddCommGroup M] [Module K M] [Finite M] :
    Real.logb (Fintype.card K) (Nat.card M) = Module.finrank K M := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, Nat.cast_pow, Real.logb_pow,
    Real.logb_self_eq_one (one_lt_card K), mul_one]

end PartitionRank
