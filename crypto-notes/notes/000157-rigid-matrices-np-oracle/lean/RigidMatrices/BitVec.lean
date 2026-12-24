import Mathlib

/-! # The number of bit strings -/

@[simp] theorem BitVec.card_eq (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := FinEnum.card_eq_fintypeCard.symm
