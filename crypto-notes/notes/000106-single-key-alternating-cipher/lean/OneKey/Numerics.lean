import OneKey.Counting.ChainSystem

/-!
# The block length is large whenever the bounds say anything
-/

namespace OneKey

variable {r n : ℕ}

theorem le_loss (hr : 1 ≤ r) (hn : 1 ≤ n) : 2 ^ 18 ≤ loss r n := by
  have : (64 * 1 * 1) ^ 3 ≤ (64 * r * n) ^ 3 := by gcongr
  rw [loss]
  exact_mod_cast this

theorem large_of_loss_pow_le (hr : 1 ≤ r) (hn : 1 ≤ n) (h : loss r n ^ r ≤ 2 ^ n) : 32 ≤ n ∧ r + 1 ≤ n := by
  have h : ((64 * r * n) ^ 3) ^ r ≤ 2 ^ n := by
    rw [loss] at h
    exact_mod_cast h
  have first : (64 * 1 * n) ^ 3 ≤ 2 ^ n := le_trans (le_trans (by gcongr) (Nat.le_self_pow (by omega) _)) h
  have second : 2 ^ (18 * r) ≤ 2 ^ n :=
    calc _ = ((64 * 1 * 1) ^ 3) ^ r := pow_mul 2 18 r
      _ ≤ _ := le_trans (by gcongr) h
  have rounds := (Nat.pow_le_pow_iff_right (by omega)).1 second
  have small : ∀ n < 32, 1 ≤ n → ¬(64 * 1 * n) ^ 3 ≤ 2 ^ n := by decide
  exact ⟨not_lt.1 fun lt => small n lt hn first, by omega⟩

theorem factorial_large (h : 32 ≤ n) : 2 * n ^ 2 * (2 ^ n) ^ 3 ≤ n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    calc _ = (n + 1) * (2 * (8 * (n + 1)) * (2 ^ n) ^ 3) := by ring
      _ ≤ (n + 1) * (2 * n ^ 2 * (2 ^ n) ^ 3) := by gcongr; nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ ih

end OneKey
