import Majority.Definitions.Circuits
import Shared.LinearAlgebra.Logb

/-!
# The iterated logarithm
-/

namespace Majority
open Filter Real

/-- A tower of `k` twos. The fourth hyperoperation is repeated exponentiation. -/
def tower (k : ℕ) : ℕ := hyperoperation 4 2 k

@[simp] theorem tower_zero : tower 0 = 1 := hyperoperation_ge_three_eq_one 1 2

theorem tower_succ (k : ℕ) : tower (k + 1) = 2 ^ tower k := by rw [tower, hyperoperation_recursion, hyperoperation_three, tower]

theorem lt_tower (k : ℕ) : k < tower k := by
  induction k with
  | zero => simp
  | succ k ih => exact tower_succ k ▸ Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem exists_iterate_le_one_iff (k : ℕ) (x : ℝ) : (∃ j ≤ k, (logb 2)^[j] x ≤ 1) ↔ x ≤ tower k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt x 1 with small | large
    · exact iff_of_true ⟨0, Nat.zero_le _, small⟩ (small.trans (Nat.one_le_cast.2 (Nat.zero_lt_of_lt (lt_tower _))))
    rw [tower_succ, Nat.cast_pow, Nat.cast_ofNat, ← logb_le_iff_le_pow one_lt_two (by linarith), ← ih]
    refine ⟨?_, fun ⟨j, hj, h⟩ => ⟨j + 1, by omega, h⟩⟩
    rintro ⟨_ | j, hj, h⟩
    exacts [(large.not_ge h).elim, ⟨j, by omega, h⟩]

theorem logStar_le_iff {n k : ℕ} : logStar n ≤ k ↔ n ≤ tower k := by
  obtain ⟨j, -, reached⟩ := (exists_iterate_le_one_iff n n).2 (Nat.cast_le.2 (lt_tower n).le)
  rw [← Nat.cast_le (α := ℝ) (m := n), ← exists_iterate_le_one_iff]
  exact ⟨fun h => ⟨_, h, Nat.sInf_mem (s := {k | (logb 2)^[k] n ≤ 1}) ⟨j, reached⟩⟩, fun ⟨j, hj, h⟩ => (Nat.sInf_le h).trans hj⟩

theorem logStar_mono : Monotone logStar := fun _ _ h => logStar_le_iff.2 (h.trans (logStar_le_iff.1 le_rfl))

theorem logStar_le_succ {m n : ℕ} (h : m ≤ 2 ^ n) : logStar m ≤ logStar n + 1 :=
  logStar_le_iff.2 (tower_succ _ ▸ h.trans (Nat.pow_le_pow_right two_pos (logStar_le_iff.1 le_rfl)))

theorem logStar_one : logStar 1 = 0 := Nat.le_zero.1 (logStar_le_iff.2 tower_zero.ge)

theorem logStar_two_pow {n : ℕ} (hn : 1 ≤ n) : logStar (2 ^ n) = logStar n + 1 := eq_of_forall_ge_iff fun
  | 0 => iff_of_false (mt logStar_le_iff.1 (tower_zero ▸ (Nat.one_lt_two_pow (by omega)).not_ge)) (by omega)
  | k + 1 => by rw [Nat.add_le_add_iff_right, logStar_le_iff, logStar_le_iff, tower_succ, Nat.pow_le_pow_iff_right one_lt_two]

theorem eventually_le_logStar (K : ℝ) : ∀ᶠ n in atTop, K ≤ logStar n := by
  filter_upwards [eventually_gt_atTop (tower ⌈K⌉₊)] with n hn
  exact (Nat.le_ceil K).trans (Nat.cast_le.2 (not_le.1 (mt logStar_le_iff.1 hn.not_ge)).le)

end Majority
