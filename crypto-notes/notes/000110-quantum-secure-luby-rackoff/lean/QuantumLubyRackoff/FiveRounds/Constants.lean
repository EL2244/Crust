import QuantumLubyRackoff.Method.Sums

/-! # The constant 6 (Step 3 of Proposition 11.8) -/

namespace QuantumLubyRackoff.Five
open Finset
variable {n : ℝ} {q : ℕ}

theorem totalError_le {η : ℕ → ℝ} (a b : ℝ) (h : ∀ t, η t = a * √(t / n) + b * √(1 / n))
    (nonneg : 0 ≤ a ∧ 0 ≤ b := by norm_num) : totalError η q ^ 2 ≤ ((a * (4 / 3 * √(q ^ 3)) + 2 * b * q) / √n) ^ 2 := by
  obtain ⟨ha, hb⟩ := nonneg
  have value : totalError η q = (a * totalError (fun t => √t) q + 2 * b * q) / √n := by
    unfold totalError
    induction q with
    | zero => simp
    | succ t earlier =>
      rw [sum_range_succ, sum_range_succ, earlier, h, h, Real.sqrt_div t.cast_nonneg, Real.sqrt_div (Nat.cast_nonneg _),
        Real.sqrt_div zero_le_one, Real.sqrt_one]
      push_cast
      ring
  have roots : 0 ≤ totalError (fun t => √t) q := sum_nonneg fun _ _ => by positivity
  rw [value]
  gcongr
  exact totalError_sqrt_le q

theorem le_sqrt_cube (q : ℕ) : q ≤ √(q ^ 3) := Real.le_sqrt_of_sq_le <| by
  exact_mod_cast (by nlinarith [Nat.mul_le_mul_left q (Nat.le_mul_self q)] : q ^ 2 ≤ q ^ 3)

/-- What we may assume because the bound is otherwise at least 1. -/
theorem small_of_bound_lt_one (pos : 0 < n) (some : q ≠ 0) (h : 6 * (√(q ^ 3) + q) / √n < 1) :
    q / n ≤ 1 / 144 ∧ q ^ 3 / n ≤ 1 / 36 ∧ 2 / √(n * n) ≤ √(1 / n) / 6 := by
  have root := Real.sqrt_pos.2 pos
  have one : (1 : ℝ) ≤ q := mod_cast Nat.pos_of_ne_zero some
  have cube := le_sqrt_cube q
  rw [div_lt_one root] at h
  have linear := pow_le_pow_left₀ (by positivity) (by linarith : 12 * q ≤ √n) 2
  have cubic := pow_le_pow_left₀ (by positivity) (by linarith : 6 * √(q ^ 3) ≤ √n) 2
  rw [Real.sq_sqrt pos.le] at linear cubic
  rw [mul_pow, Real.sq_sqrt (by positivity)] at cubic
  refine ⟨(div_le_iff₀ pos).2 (by nlinarith), (div_le_iff₀ pos).2 (by linarith), ?_⟩
  rw [Real.sqrt_mul pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The errors of Lemmas 11.4 and 11.5, on two orthogonal parts of norms `p₀` and `p₁`, combine by Cauchy–Schwarz. -/
theorem combine_errors {u v p₀ p₁ p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (parts : p₀ ^ 2 + p₁ ^ 2 = p ^ 2) :
    3.471 * u * p₀ + 1.415 * (2 * v + u) * p₁ ≤ (3.75 * u + 2.83 * v) * p := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow _ p, ← parts]
  calc _ ≤ ((3.471 * u) ^ 2 + (1.415 * (2 * v + u)) ^ 2) * (p₀ ^ 2 + p₁ ^ 2) := by
        linarith [sq_nonneg (3.471 * u * p₁ - 1.415 * (2 * v + u) * p₀)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hu hv, sq_nonneg u]) (by positivity)

/-- The distance ε₁ and the bad part ε₂ together stay within the bound of the theorem. -/
theorem errors_le_bound (n : ℝ) (q : ℕ) :
    √(totalError (fun t => 3.75 * √(t / n) + 2.83 * √(1 / n) + √(1 / n) / 6) q ^ 2 +
      totalError (fun t => 2.47 * √(t / n) + √(1 / n) / 6) q ^ 2) ≤ 6 * (√(q ^ 3) + q) / √n := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add (totalError_le (n := n) 3.75 (2.83 + 1 / 6) fun _ => by ring)
    (totalError_le (n := n) 2.47 (1 / 6) fun _ => by ring)).trans ?_⟩
  rw [div_pow, div_pow, div_pow, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (le_sqrt_cube q) q.cast_nonneg, sq_nonneg (q : ℝ), sq_nonneg √(q ^ 3)]

end QuantumLubyRackoff.Five
