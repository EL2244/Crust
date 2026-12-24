import SmallMemory.Attacks.Grover.Lookups
import SmallMemory.Attacks.Grover.Channels

/-!
# Grover's algorithm on a whole batch (Section 5.2)

* `Runs`, `Subroutines` and `Channels` give rules for writing quantum attacks, and turn the result into an eavesdropper.
* `Blocks`, `Placement` and `Search` find about `N / B` wanted rows of a table in about `√B` parallel steps.
* `Lookups` does this at every level of the tree.

It remains to add up the queries, the memory and the errors.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
variable {n h B : ℕ}

theorem names_le (hB : 0 < B) (hBN : B ≤ 2 ^ n) : (capacity n B : ℝ) ≤ 2 * N n / B := by
  have : capacity n B * B ≤ 2 * 2 ^ n := by have := Nat.div_mul_le_self (2 ^ n) B; rw [capacity, Nat.succ_mul]; omega
  rw [le_div_iff₀ (Nat.cast_pos.2 hB), N]
  exact_mod_cast this

theorem queries_le (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    ((3 * n * (capacity n B * factor n B ^ (h + 1)) : ℕ) : ℝ) ≤ n * N n / B * (1650 * n ^ 2 * √B) ^ (h + 1) := by
  have root : (B.sqrt : ℝ) ≤ √B := Real.nat_sqrt_le_real_sqrt
  have six : (6 : ℝ) ≤ 6 ^ (h + 1) := le_self_pow₀ (by norm_num) h.succ_ne_zero
  have := names_le hB hBN
  have := N_pos n
  push_cast [factor]
  calc _ ≤ 3 * n * (2 * N n / B * (275 * n ^ 2 * √B) ^ (h + 1)) := by gcongr
    _ = n * N n / B * (6 * (275 * n ^ 2 * √B) ^ (h + 1)) := by ring
    _ ≤ n * N n / B * (6 ^ (h + 1) * (275 * n ^ 2 * √B) ^ (h + 1)) := by gcongr
    _ = _ := by rw [← mul_pow]; congr 2; ring

theorem memory_le (hn : 40 ≤ n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    ((2 * n ^ 3 + 28 * n ^ 5 * capacity n B : ℕ) : ℝ) ≤ n ^ 7 * N n / B := by
  have : 2 * (2 * n ^ 3 + 28 * n ^ 5 * capacity n B) ≤ n ^ 7 * capacity n B := by
    have : n ^ 3 ≤ n ^ 5 * capacity n B :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    linarith [Nat.mul_le_mul_right (n ^ 5 * capacity n B) (Nat.mul_le_mul hn hn), Nat.zero_le (n ^ 3)]
  have := (Nat.cast_le (α := ℝ)).2 this
  have := mul_le_mul_of_nonneg_left (names_le hB hBN) (show (0 : ℝ) ≤ n ^ 7 by positivity)
  push_cast [div_eq_mul_inv] at *
  linarith

/-- There are at most `2 ^ (n² / 10 + O(n))` queries, so the errors add up to `2 ^ (-Ω(n²))`. -/
theorem error_le (hn : 40 ≤ n) (hh : 20 * h ≤ n) (hBN : B ≤ 2 ^ n) :
    2 * ((3 * n * (capacity n B * factor n B ^ (h + 1)) : ℕ) * (lookupError n B : ℝ)) ≤ (2 : ℝ) ^ (-n ^ 2 / 10 : ℝ) := by
  have small : 275 * n ^ 2 ≤ 2 ^ n := Nat.le_induction (by norm_num) (fun k hk ih => by rw [pow_succ 2]; nlinarith) n hn
  have few : 12 * n * capacity n B ^ 2 * factor n B ^ (h + 1) ≤ (2 ^ n) ^ (2 * h + 5) := by
    have : capacity n B ≤ 2 * 2 ^ n := by have := Nat.div_le_self (2 ^ n) B; have := n.two_pow_pos; unfold capacity; omega
    have : factor n B ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul small (B.sqrt_le_self.trans hBN)
    calc _ ≤ 12 * n * (2 * 2 ^ n) ^ 2 * (2 ^ n * 2 ^ n) ^ (h + 1) := by gcongr
      _ = 48 * n * (2 ^ n) ^ (2 * h + 4) := by generalize 2 ^ n = M; ring
      _ ≤ 2 ^ n * (2 ^ n) ^ (2 * h + 4) := Nat.mul_le_mul_right _ (by linarith [Nat.le_mul_self n])
      _ = _ := (pow_succ' _ _).symm
  have rare : (3 / 4 : ℝ) ≤ 2 ^ (-1 / 3 : ℝ) := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) <| by
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg_one]
  have exponent : 40 * (n * (2 * h + 5)) ≤ 9 * n ^ 2 := by linarith [Nat.mul_le_mul_left n hn, Nat.mul_le_mul_left n hh]
  calc _ = ((12 * n * capacity n B ^ 2 * factor n B ^ (h + 1) : ℕ) : ℝ) * (3 / 4) ^ n ^ 2 := by push_cast [lookupError]; ring
    _ ≤ (((2 ^ n) ^ (2 * h + 5) : ℕ) : ℝ) * (2 ^ (-1 / 3 : ℝ)) ^ n ^ 2 :=
        mul_le_mul (Nat.cast_le.2 few) (pow_le_pow_left₀ (by norm_num) rare _) (by positivity) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ ((n * (2 * h + 5) : ℕ) + -1 / 3 * (n ^ 2 : ℕ) : ℝ) := by
        rw [Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast, Real.rpow_natCast, pow_mul]
        push_cast
        rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two <| by
        have := (Nat.cast_le (α := ℝ)).2 exponent
        push_cast at this ⊢
        linarith [sq_nonneg (n : ℝ)]

end Attacks.Grover

open Attacks Attacks.Grover in
/-- **Proposition 5.2.** -/
theorem batchedGrover : BatchedGrover := fun n h B hn hh hB hBN => by
  obtain ⟨E, queries, memory, finds⟩ := exists_eavesdropper fun τ : Transcript n h => computes_key τ hn (by omega) hB hBN
  refine ⟨E, queries ▸ queries_le hB hBN, ((fits_query hn).prod memory).logb_card_le.trans (memory_le hn hB hBN), fun H o ho => ?_⟩
  obtain ⟨r, rfl, key⟩ := Run.exists_of_mem_support ho
  linarith [key ▸ finds o.transcript r, error_le hn hh hBN]

end SmallMemory
