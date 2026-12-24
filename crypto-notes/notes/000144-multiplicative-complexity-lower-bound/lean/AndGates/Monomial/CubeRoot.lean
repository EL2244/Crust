import Mathlib

/-! # The dimension `k` in Theorem 3.1(iii) -/

namespace AndGates.Monomial

/-- From `n = 13` on, the dimension `k = n - 1` is large enough for `r = q + 1`. -/
private theorem largest_fits {k q : ℕ} (large : 12 ≤ k) (hq : 2 ≤ q) (cube : q ^ 3 ≤ k) :
    (q + 1) ^ 2 + 2 * (k + 1) ≤ (q + 1) * k ∧ 4 * (k + 1) * q ≤ k ^ 2 := by
  have small : 6 * q ≤ k := by
    obtain rfl | three := hq.eq_or_lt
    · exact large
    · have : 9 * q ≤ q ^ 3 := Nat.mul_le_mul_right q (Nat.pow_le_pow_left three 2)
      omega
  constructor <;> nlinarith

/-- For `r = ⌈n^(1/3)⌉`, some `k ≤ 2 n^(2/3) + n^(1/3) + 2` meets the conditions of Theorem 3.3(iii). -/
theorem exists_dimension {n r : ℕ} (large : 13 ≤ n) (hr : ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊ = r) :
    2 ≤ r ∧ ∃ k < n, r ^ 2 + 2 * n ≤ r * k ∧ 4 * n * (r - 1) ≤ k ^ 2 ∧
      (k : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) + (n : ℝ) ^ (1 / 3 : ℝ) + 2 := by
  have power (j : ℕ) : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ j = (n : ℝ) ^ (j / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, mul_comm, mul_one_div]
  have nonneg := Real.rpow_nonneg n.cast_nonneg (1 / 3)
  generalize (n : ℝ) ^ (1 / 3 : ℝ) = c at *
  have cube : c ^ 3 = n := by simpa using power 3
  rw [show (n : ℝ) ^ (2 / 3 : ℝ) = c ^ 2 by simpa using (power 2).symm]
  have three : 2 < r := hr ▸ Nat.lt_ceil.2 (lt_of_pow_lt_pow_left₀ 3 nonneg (by rw [cube]; norm_cast; omega))
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have below : (q : ℝ) < c := Nat.lt_ceil.1 (by omega)
  have above : c ≤ q + 1 := by exact_mod_cast Nat.ceil_le.1 hr.le
  obtain ⟨j, low, high⟩ : ∃ j : ℕ, 2 * c ^ 2 ≤ j ∧ j < 2 * c ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  refine ⟨three.le, ?_⟩
  -- We take `k = r + ⌈2 n^(2/3)⌉`, unless `n - 1` is smaller.
  obtain proper | tooLarge := lt_or_ge (q + 1 + j) n
  · have long : 2 * n ≤ (q + 1) * j := by
      exact_mod_cast calc (2 * n : ℝ) = c * (2 * c ^ 2) := by rw [← cube]; ring
        _ ≤ (q + 1) * j := by gcongr
    have wide : 4 * n * q ≤ j ^ 2 := by
      exact_mod_cast calc (4 * n * q : ℝ) ≤ 4 * n * c := by gcongr
        _ = (2 * c ^ 2) ^ 2 := by rw [← cube]; ring
        _ ≤ (j : ℝ) ^ 2 := by gcongr
    exact ⟨_, proper, by linarith, wide.trans (Nat.pow_le_pow_left (by omega) 2), by push_cast; linarith⟩
  · have small : q ^ 3 < n := by exact_mod_cast cube ▸ pow_lt_pow_left₀ below q.cast_nonneg three_ne_zero
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have ⟨long, wide⟩ := largest_fits (k := k) (q := q) (by omega) (by omega) (by omega)
    have : (k + 1 : ℝ) ≤ q + 1 + j := by exact_mod_cast tooLarge
    exact ⟨k, by omega, long, wide, by linarith⟩

end AndGates.Monomial
