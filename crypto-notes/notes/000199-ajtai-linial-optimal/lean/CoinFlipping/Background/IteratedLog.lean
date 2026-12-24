import CoinFlipping.Definitions
import Shared.LinearAlgebra.Logb

/-! # Iterated logarithms -/

namespace CoinFlipping

open Filter Real

variable {n r c : ℕ} {a : ℝ}

theorem iterLog_succ (r : ℕ) (x : ℝ) : iterLog (r + 1) x = max 0 (logb 2 (iterLog r x)) :=
  Function.iterate_succ_apply' _ r x

theorem iterLog_nonneg (r n : ℕ) : 0 ≤ iterLog r n := by
  cases r
  exacts [Nat.cast_nonneg n, iterLog_succ _ _ ▸ le_max_left _ _]

theorem iterLog_succ_of_pos (h : 0 < iterLog (r + 1) n) : iterLog (r + 1) n = logb 2 (iterLog r n) := by
  rw [iterLog_succ] at h ⊢
  exact max_eq_right ((lt_max_iff.1 h).resolve_left (lt_irrefl 0)).le

theorem le_iterLog_succ (ha : 0 < a) : a ≤ iterLog (r + 1) n ↔ 2 ^ a ≤ iterLog r n := by
  rw [iterLog_succ, le_max_iff, or_iff_right (not_le.2 ha)]
  rcases (iterLog_nonneg r n).eq_or_lt with h | h
  · simp [← h, not_le.2 ha, rpow_pos_of_pos]
  · exact le_logb_iff_rpow_le one_lt_two h

theorem natCast_le_iterLog_succ (hc : 0 < c) : (c : ℝ) ≤ iterLog (r + 1) n ↔ 2 ^ c ≤ iterLog r n := by
  rw [le_iterLog_succ (Nat.cast_pos.2 hc), rpow_natCast]

/-- Undoing a logarithm at least doubles a number. -/
theorem two_pow_le_iterLog (h : 1 ≤ iterLog (r + c) n) : 2 ^ c ≤ iterLog r n := by
  induction c generalizing r with
  | zero => simpa using h
  | succ c ih =>
    refine le_trans (pow_le_pow_right₀ one_le_two Nat.lt_two_pow_self) ((natCast_le_iterLog_succ (Nat.two_pow_pos c)).1 ?_)
    exact_mod_cast ih (r := r + 1) (by rwa [Nat.add_right_comm])

theorem iterLog_succ_le (r n : ℕ) : iterLog (r + 1) n ≤ iterLog r n :=
  (iterLog_succ r n).trans_le (max_le (iterLog_nonneg r n) (logb_two_le_self (iterLog_nonneg r n)))

theorem iterLog_anti (n : ℕ) : Antitone fun r => iterLog r n := antitone_nat_of_succ_le fun r => iterLog_succ_le r n

theorem iterLog_le_self (r n : ℕ) : iterLog r n ≤ n := iterLog_anti n r.zero_le

theorem tendsto_iterLog (r : ℕ) : Tendsto (fun n : ℕ => iterLog r n) atTop atTop := by
  induction r with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ r ih =>
    simp only [iterLog_succ]
    exact tendsto_atTop_mono (fun _ => le_max_right _ _) ((tendsto_logb_atTop one_lt_two).comp ih)

/-- `log* n` is the least `r` with `log⁽ʳ⁾ n ≤ 1`. -/
theorem logStar_le_iff : logStar n ≤ r ↔ iterLog r n ≤ 1 := by
  have reached : iterLog n n ≤ 1 := not_lt.1 fun h =>
    not_le.2 (Nat.lt_two_pow_self (n := n)) <| by
      have : (2 : ℝ) ^ n ≤ n := two_pow_le_iterLog (r := 0) (c := n) (n := n) (by rw [zero_add]; exact h.le)
      exact_mod_cast this
  exact ⟨fun h => (iterLog_anti n h).trans (Nat.sInf_mem (s := {r | iterLog r n ≤ 1}) ⟨n, reached⟩),
    fun h => Nat.sInf_le h⟩

theorem lt_logStar_iff : r < logStar n ↔ 1 < iterLog r n := by rw [← not_le, logStar_le_iff, not_le]

theorem two_pow_le_iterLog_of_lt_logStar (h : r + c < logStar n) : 2 ^ c ≤ iterLog r n :=
  two_pow_le_iterLog (lt_logStar_iff.1 h).le

theorem tendsto_logStar : Tendsto logStar atTop atTop :=
  tendsto_atTop.2 fun r => (tendsto_atTop.1 (tendsto_iterLog r) 2).mono fun _ h =>
    (lt_logStar_iff.2 (one_lt_two.trans_le h)).le

end CoinFlipping
