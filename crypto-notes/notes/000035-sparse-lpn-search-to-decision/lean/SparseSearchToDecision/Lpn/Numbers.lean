import SparseSearchToDecision.Background.PowBound
import SparseSearchToDecision.Lpn.Algorithm

/-!
# The arithmetic of Theorem 6.1

The advice has `n ^ O(L)` values. With the number of samples in the theorem, reading and selecting each fail with
probability at most `1 / n`.
-/

namespace SparseSearchToDecision.Lpn
open Complexity Cryptography

variable {n m k b L M : ℕ}

/-! ## Counting the advice -/

/-- The number of ways to write at most `L` samples. -/
theorem written_count_le (two : 2 ≤ n) (m_le : m ≤ n ^ k) :
    (Fintype.card (Fin (m - 1) × Sample n k) + 1) ^ L ≤ (n ^ L) ^ (2 * k + 3) := by
  have pairs : Fintype.card (Fin (m - 1) × Sample n k) = (m - 1) * (n ^ k * 2) := by simp
  rw [pairs, pow_right_comm]
  exact Nat.pow_le_pow_left (by pow_bound) L

/-- The number of ways to fix at most `2 k L` bits. -/
theorem bits_count_le (two : 2 ≤ n) : (Fintype.card (Fin n × F2) + 1) ^ (2 * k * L) ≤ (n ^ L) ^ (8 * k) :=
  calc _ = (n * 2 + 1) ^ (2 * k * L) := by simp
    _ ≤ (n ^ 4) ^ (2 * k * L) := Nat.pow_le_pow_left (by pow_bound) _
    _ = (n ^ L) ^ (8 * k) := by rw [← pow_mul, ← pow_mul]; exact congrArg (n ^ ·) (by ring)

theorem card_advice_le (two : 2 ≤ n) (m_le : m ≤ n ^ k) (L_pos : 0 < L) :
    Fintype.card (Advice n m k L) ≤ (n ^ L) ^ (20 * k + 4) := by
  have n_le : n ≤ n ^ L := Nat.le_self_pow L_pos.ne' n
  have targets : n ^ k ≤ (n ^ L) ^ k := Nat.pow_le_pow_left n_le k
  have written := (Table.card_le (Fin (m - 1)) (Sample n k) L).trans (written_count_le two m_le)
  have bits := (Table.card_le (Fin n) F2 (2 * k * L)).trans (bits_count_le two)
  have total := Nat.mul_le_mul (m_le.trans targets) <| Nat.mul_le_mul targets <| Nat.mul_le_mul written <|
    Nat.mul_le_mul n_le <| Nat.mul_le_mul bits bits
  have powers (T : ℕ) : T ^ k * (T ^ k * (T ^ (2 * k + 3) * (T * (T ^ (8 * k) * T ^ (8 * k))))) = T ^ (20 * k + 4) := by
    simp only [← pow_add, ← pow_succ']
    exact congrArg (T ^ ·) (by ring)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  exact total.trans_eq (powers _)

/-! ## The two errors -/

/-- A union bound over `n ^ c` events, each of probability `exp (-Ω(c log n))`. -/
theorem mul_exp_neg_le {N c : ℕ} {y : ℝ} (two : 2 ≤ n) (few : N ≤ n ^ c) (rare : 2 * (c + 1) * Nat.log 2 n ≤ y) :
    N * Real.exp (-y) ≤ 1 / n := by
  have log_pos : 0 < Nat.log 2 n := Nat.log_pos one_lt_two two
  have digits : n ≤ 2 ^ (2 * Nat.log 2 n) :=
    (Nat.lt_pow_succ_log_self one_lt_two n).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have count : N * n ≤ 2 ^ (2 * Nat.log 2 n * (c + 1)) :=
    calc N * n ≤ n ^ (c + 1) := Nat.mul_le_mul_right n few
      _ ≤ _ := (Nat.pow_le_pow_left digits _).trans_eq (pow_mul _ _ _).symm
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos y) (Nat.cast_pos.2 (by omega)), one_mul]
  calc (N * n : ℝ) ≤ 2 ^ (2 * Nat.log 2 n * (c + 1)) := mod_cast count
    _ ≤ Real.exp y := (two_pow_le_exp _).trans (Real.exp_le_exp.2 (by push_cast; linarith))

/-- With `O(L² log n)` batches, all `n` bits are read correctly. -/
theorem reading_error_le (two : 2 ≤ n) (k_pos : 0 < k) (m_pos : 0 < m) (b_pos : 0 < b) (L_pos : 0 < L)
    (enough : 2 ^ 29 * k ^ 2 * (b * L ^ 3 * m) * Nat.log 2 n ≤ M) :
    n * Real.exp (-((M / (m * listLength b L) : ℕ) * (1 / (6 * k * L) : ℝ) ^ 2 / 2)) ≤ 1 / n := by
  have many_batches : 512 * k ^ 2 * L ^ 2 * Nat.log 2 n ≤ M / (m * listLength b L) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos m_pos (NeZero.pos _))]
    calc _ ≤ 512 * k ^ 2 * L ^ 2 * Nat.log 2 n * (m * (2 ^ 20 * b * L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (listLength_le b_pos L_pos))
      _ ≤ M := le_of_eq_of_le (by ring) enough
  generalize M / (m * listLength b L) = r at many_batches ⊢
  replace many_batches : (512 * k ^ 2 * L ^ 2 * Nat.log 2 n : ℝ) ≤ r := mod_cast many_batches
  refine mul_exp_neg_le (c := 1) two (pow_one n).ge ?_
  rw [div_pow, one_pow, mul_one_div, div_div, le_div_iff₀ (by positivity), Nat.cast_one]
  linarith [show (0 : ℝ) ≤ k ^ 2 * L ^ 2 * Nat.log 2 n by positivity]

/-- With `O(L n log n / (1 - 2η)²)` samples, the key is selected from `n ^ O(L)` candidates. -/
theorem selection_error_le {N c : ℕ} {η : ℝ} (two : 2 ≤ n) (L_pos : 0 < L) (lt_half : η < 1 / 2) (few : N ≤ (n ^ L) ^ c)
    (enough : (8 * (c + 1) : ℕ) * (L * n / (1 - 2 * η) ^ 2) * Nat.log 2 n ≤ M) :
    N * Real.exp (-((1 - 2 * η) ^ 2 * M / (4 * n))) ≤ 1 / n := by
  have one_le_L : (1 : ℝ) ≤ L := mod_cast L_pos
  have slack : (n * Nat.log 2 n : ℝ) ≤ L * (n * Nat.log 2 n) := le_mul_of_one_le_left (by positivity) one_le_L
  refine mul_exp_neg_le two (few.trans_eq (pow_mul n L c).symm) ?_
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) 2)] at enough
  rw [le_div_iff₀ (by positivity)]
  push_cast at enough ⊢
  linarith

/-- Half of `C (X + Y) log n` samples meet the needs `c X log n` and `c' Y log n` of the two steps. -/
theorem le_half {C c c' X m' : ℕ} {Y : ℝ} (two : 2 ≤ n) (X_pos : 0 < X) (Y_nonneg : 0 ≤ Y) (first : 2 * c < C)
    (second : 2 * c' < C) (enough : C * (X + Y) * Nat.log 2 n ≤ m') :
    c * X * Nat.log 2 n ≤ m' / 2 ∧ c' * Y * Nat.log 2 n ≤ (m' / 2 : ℕ) := by
  have unit : (1 : ℝ) ≤ X * Nat.log 2 n := mod_cast Nat.mul_pos X_pos (Nat.log_pos one_lt_two two)
  have rest : 0 ≤ Y * Nat.log 2 n := by positivity
  have rounding : (m' : ℝ) ≤ 2 * (m' / 2 : ℕ) + 1 := mod_cast (by omega : m' ≤ 2 * (m' / 2) + 1)
  have both {d : ℕ} (small : 2 * d < C) : d * (X * Nat.log 2 n) + d * (Y * Nat.log 2 n) ≤ (m' / 2 : ℕ) := by
    have scaled := mul_le_mul_of_nonneg_right (show (2 * d + 1 : ℝ) ≤ C from mod_cast small)
      (add_nonneg (zero_le_one.trans unit) rest)
    linarith
  refine ⟨Nat.cast_le (α := ℝ).1 ?_, ?_⟩
  · push_cast
    linarith [both first, mul_nonneg c.cast_nonneg rest]
  · linarith [both second, mul_nonneg c'.cast_nonneg (zero_le_one.trans unit)]

end SparseSearchToDecision.Lpn
