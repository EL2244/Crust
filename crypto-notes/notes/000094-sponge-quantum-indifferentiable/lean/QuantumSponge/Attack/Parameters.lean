import Mathlib

/-! # The parameters of the attack

The search has rows of length 2m, with m about 2^(c/3), on paths of ℓ blocks. The test compares 2^j bits, which is so many that a
simulator with `n` queries for each call cannot find a collision on them. -/

noncomputable section
namespace QuantumSponge.Attack

theorem exists_rows (c : ℕ) : ∃ m : ℕ, 2 ^ c ≤ m ^ 3 ∧ 4 * m ^ 3 ≤ 2 ^ (c + 4) ∧ m ≤ 2 ^ c ∧ c ^ 2 ≤ 27 * m ∧
    m ≤ 2 * (2 : ℝ) ^ (c / 3 : ℝ) := by
  obtain ⟨e, lower, upper⟩ : ∃ e, c ≤ e * 3 ∧ e * 3 ≤ c + 2 := ⟨(c + 2) / 3, by omega, by omega⟩
  have mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos h
  refine ⟨2 ^ e, ?_, ?_, mono (by omega), ?_, ?_⟩
  · rw [← pow_mul]; exact mono lower
  · rw [← pow_mul]; exact (Nat.mul_le_mul_left 4 (mono upper)).trans_eq (by ring)
  · linarith [Nat.pow_le_pow_left (show c ≤ 6 * (e / 2) + 3 by omega) 2, two_mul_le_add_sq (e / 2) 1,
      (Nat.two_mul_sq_add_one_le_two_pow_two_mul (e / 2)).trans (mono (Nat.mul_div_le e 2))]
  · have real : (e : ℝ) * 3 ≤ c + 2 := by exact_mod_cast upper
    calc ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ (1 + c / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_one]

theorem exists_length {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ ℓ : ℕ, c + 4 ≤ r * ℓ ∧ ℓ ≤ c + 5 ∧ (ℓ : ℝ) ≤ 5 * (1 + c / r) := by
  refine ⟨c / r + 5, ?_, Nat.add_le_add_right (Nat.div_le_self c r) 5, ?_⟩
  · linarith [Nat.lt_mul_div_succ c hr, Nat.succ_le_of_lt hr]
  · push_cast
    linarith [Nat.cast_div_le (α := ℝ) (m := c) (n := r), show (0 : ℝ) ≤ c / r by positivity]

theorem exists_bits {n : ℕ} (hn : 1 ≤ n) : ∃ a : ℕ, 0 < a ∧ n < 2 ^ a ∧ a ≤ 2 * Real.log (2 * n) := by
  refine ⟨Nat.log 2 n + 1, Nat.succ_pos _, Nat.lt_pow_succ_log_self one_lt_two n, ?_⟩
  have power : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have logs := Real.log_le_log (by positivity) power
  rw [Real.log_pow] at logs
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n + 1)]

theorem exists_parameters (r c n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) : ∃ m ℓ j : ℕ,
    2 ^ c ≤ m ^ 3 ∧ 4 * m ^ 3 ≤ (2 ^ r) ^ ℓ ∧ 128 * (2 * n * (9 * m * ℓ) + 1) ^ 3 ≤ 2 ^ 2 ^ j ∧
    ((9 * m * ℓ + 2 * 2 ^ j * (ℓ + j + 3) : ℕ) : ℝ) ≤ 2 * 10 ^ 6 * (1 + c / r) * ((2 : ℝ) ^ (c / 3 : ℝ) + Real.log (2 * n) ^ 2) := by
  obtain ⟨m, few, many, small, square, hm⟩ := exists_rows c
  obtain ⟨ℓ, long, short, hℓ⟩ := exists_length hr c
  obtain ⟨a, pos, bits, ha⟩ := exists_bits hn
  obtain ⟨j, enough, least⟩ : ∃ j, 7 + (a + 2 * c + 7) * 3 ≤ 2 ^ j ∧ 2 ^ j ≤ 62 * a + 12 * c := by
    refine ⟨Nat.log 2 (7 + (a + 2 * c + 7) * 3) + 1, (Nat.lt_pow_succ_log_self one_lt_two _).le, ?_⟩
    have := Nat.pow_log_le_self 2 (x := 7 + (a + 2 * c + 7) * 3) (by omega)
    omega
  refine ⟨m, ℓ, j, few, many.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos long), ?_, ?_⟩
  · have blocks : ℓ ≤ 5 * 2 ^ c := by have := Nat.lt_two_pow_self (n := c); omega
    have calls : 9 * m * ℓ ≤ 64 * (2 ^ c * 2 ^ c) := by linarith [Nat.mul_le_mul small blocks, Nat.zero_le (2 ^ c * 2 ^ c)]
    have total : 2 * n * (9 * m * ℓ) < 2 ^ (a + 2 * c + 7) := calc
      _ < 2 * 2 ^ a * (64 * (2 ^ c * 2 ^ c)) := Nat.mul_lt_mul_of_lt_of_le (by omega) calls (by positivity)
      _ = _ := by ring
    calc _ ≤ 128 * (2 ^ (a + 2 * c + 7)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total 3)
      _ = 2 ^ (7 + (a + 2 * c + 7) * 3) := by rw [pow_add 2 7, pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos enough
  · have one : 0 < ℓ := Nat.pos_of_ne_zero fun zero => by simp [zero] at long
    have each : ℓ + j + 3 ≤ 4 * (ℓ * 2 ^ j) := by
      have := Nat.lt_two_pow_self (n := j)
      have := Nat.le_mul_of_pos_left (2 ^ j) one
      have := Nat.le_mul_of_pos_right ℓ (Nat.two_pow_pos j)
      omega
    have test : (2 ^ j) ^ 2 ≤ 8000 * (m + a ^ 2) := by
      have := Nat.pow_le_pow_left least 2
      zify at this square ⊢
      linarith [sq_nonneg (5 * (a : ℤ) - c), sq_nonneg (c : ℤ), sq_nonneg (a : ℤ)]
    have total : 9 * m * ℓ + 2 * 2 ^ j * (ℓ + j + 3) ≤ 10 ^ 5 * ℓ * (m + a ^ 2) := by
      linarith [Nat.mul_le_mul_left (2 ^ j) each, Nat.mul_le_mul_left ℓ test, Nat.zero_le (ℓ * m), Nat.zero_le (ℓ * a ^ 2)]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (c / 3 : ℝ) := by positivity
    calc _ ≤ (10 : ℝ) ^ 5 * ℓ * (m + (a : ℝ) ^ 2) := by exact_mod_cast total
      _ ≤ 10 ^ 5 * (5 * (1 + c / r)) * (4 * (2 : ℝ) ^ (c / 3 : ℝ) + (2 * Real.log (2 * n)) ^ 2) := by gcongr; linarith
      _ = _ := by ring

end QuantumSponge.Attack
