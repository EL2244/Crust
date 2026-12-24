import Mathlib

/-! # Dividing the players into blocks -/

namespace CoinFlipping

open Finset

/-- The players can be divided into `N` blocks whose sizes differ by at most one. -/
theorem exists_blocks (n : ℕ) {N : ℕ} (hN : 0 < N) : ∃ block : Fin n → Fin N,
    (∀ k, n / N ≤ #{i | block i = k}) ∧ ∀ B : Finset (Fin N), (#{i | block i ∈ B} : ℝ) ≤ #B * (n / N + 1) := by
  have : NeZero N := ⟨hN.ne'⟩
  have size (k : Fin N) : #{i : Fin n | Fin.ofNat N i = k} = n / N + if k % N < n % N then 1 else 0 := by
    rw [← Nat.count_modEq_card n hN k, Nat.count_eq_card_filter_range, card_filter, card_filter, sum_range]
    simp only [Nat.ModEq, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt k.2]
  refine ⟨fun i => Fin.ofNat N i, fun k => (Nat.le_add_right ..).trans (size k).ge, fun B => ?_⟩
  rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun k _ => ?_
  rw [size, Nat.cast_add]
  exact add_le_add Nat.cast_div_le (by split_ifs <;> simp)

end CoinFlipping
