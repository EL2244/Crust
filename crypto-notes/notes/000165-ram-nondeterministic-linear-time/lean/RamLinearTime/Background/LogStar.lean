import RamLinearTime.Definitions

/-! # The iterated logarithm is the inverse of the tower function -/

namespace RamLinearTime

/-- A tower of `k` twos. -/
def tower (k : ℕ) : ℕ := hyperoperation 4 2 k

@[simp] theorem tower_zero : tower 0 = 1 := hyperoperation_ge_three_eq_one 1 2

theorem tower_succ (k : ℕ) : tower (k + 1) = 2 ^ tower k := (hyperoperation_recursion 3 2 k).trans (hyperoperation_three ..)

theorem tower_strictMono : StrictMono tower := strictMono_nat_of_lt_succ fun k => tower_succ k ▸ Nat.lt_two_pow_self

theorem lt_tower (k : ℕ) : k < tower k := by simpa using tower_strictMono.add_le_nat k 0

theorem exists_iterate_logb_le_one (k : ℕ) (x : ℝ) : (∃ j ≤ k, (Real.logb 2)^[j] x ≤ 1) ↔ x ≤ tower k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    by_cases small : x ≤ 1
    · exact iff_of_true ⟨0, Nat.zero_le _, small⟩ (small.trans (Nat.one_le_cast.2 (Nat.zero_lt_of_lt (lt_tower _))))
    rw [tower_succ, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by linarith), ← ih]
    constructor
    · rintro ⟨_ | j, le, h⟩
      exacts [absurd h small, ⟨j, by omega, h⟩]
    · exact fun ⟨j, le, h⟩ => ⟨j + 1, by omega, h⟩

variable {m n k : ℕ}

theorem logStar_le_iff : logStar n ≤ k ↔ n ≤ tower k := by
  rw [← Nat.cast_le (α := ℝ) (m := n), ← exists_iterate_logb_le_one]
  obtain ⟨j, -, some⟩ := (exists_iterate_logb_le_one n n).2 (Nat.cast_le.2 (lt_tower n).le)
  exact ⟨fun le => ⟨_, le, Nat.sInf_mem (s := {k | (Real.logb 2)^[k] n ≤ 1}) ⟨j, some⟩⟩,
    fun ⟨j, le, h⟩ => (Nat.sInf_le h).trans le⟩

theorem lt_logStar_iff : k < logStar n ↔ tower k < n := by rw [← not_le, logStar_le_iff, not_le]

theorem le_tower_logStar (n : ℕ) : n ≤ tower (logStar n) := logStar_le_iff.1 le_rfl

theorem logStar_mono (le : m ≤ n) : logStar m ≤ logStar n := logStar_le_iff.2 (le.trans (le_tower_logStar n))

theorem logStar_pos_iff : 0 < logStar n ↔ 2 ≤ n := by rw [lt_logStar_iff, tower_zero, Nat.lt_iff_add_one_le]

theorem logStar_pos (two : 2 ≤ n) : 0 < logStar n := logStar_pos_iff.2 two

theorem logStar_le_self (n : ℕ) : logStar n ≤ n := logStar_le_iff.2 (lt_tower n).le

theorem logStar_le_log2 (n : ℕ) : logStar n ≤ n.log2 + 1 :=
  logStar_le_iff.2 (tower_succ _ ▸ Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (lt_tower _)))

/-- One exponential adds one to `log*`. -/
theorem logStar_le_succ (le : m ≤ 2 ^ n) : logStar m ≤ logStar n + 1 :=
  logStar_le_iff.2 (tower_succ _ ▸ le.trans (Nat.pow_le_pow_right Nat.two_pos (le_tower_logStar n)))

/-- `log*` grows without bound. -/
theorem eventually_le_logStar (k : ℕ) : ∀ᶠ n in Filter.atTop, k ≤ logStar n :=
  (Filter.eventually_gt_atTop (tower k)).mono fun _ lt => (lt_logStar_iff.2 lt).le

end RamLinearTime
