import Shared.LinearAlgebra.Logb

/-!
# The batch sizes and the powers (Section 3.2)

The batch sizes double, and the power of a dial grows as the square root of its batch size. So both the powers and the shares
of the margin form geometric series.
-/

noncomputable section

namespace ParityThreshold

open Finset Real

/-- The numbers of bits, gates and free bits, under the hypotheses of Theorem 1.2. -/
structure Parameters where
  (n m k : ℕ)
  m_pos : 0 < m
  k_large : logb 2 (32 * m) ^ 2 ≤ k
  n_large : 10 ^ 5 * m * k ≤ n

namespace Parameters

variable (P : Parameters) {j : ℕ}

/-- `L = log (32 m)`. -/
def L : ℝ := logb 2 (32 * P.m)

/-- The batch size of each gate's dial number `j`. -/
def r (j : ℕ) : ℕ := 2 ^ j * ⌈(P.n / (16 * P.m) : ℝ)⌉₊

/-- The power of each gate's dial number `j`. -/
def u (j : ℕ) : ℕ := ⌈600 * P.k * √(P.r j / P.n) + 160 * P.L⌉₊

theorem one_le_m : (1 : ℝ) ≤ P.m := Nat.one_le_cast.2 P.m_pos

theorem five_le_L : 5 ≤ P.L := by
  rw [L]
  exact_mod_cast (le_logb_iff_pow_le (k := 5) (x := 32 * P.m) one_lt_two (by linarith [P.one_le_m])).2
    (by linarith [P.one_le_m])

theorem L_sq_le : P.L ^ 2 ≤ P.k := P.k_large

theorem L_le_k : P.L ≤ P.k := by nlinarith [P.five_le_L, P.L_sq_le]

theorem one_le_k : (1 : ℝ) ≤ P.k := by linarith [P.five_le_L, P.L_le_k]

theorem mk_le : (10 ^ 5 * P.m * P.k : ℝ) ≤ P.n := by exact_mod_cast P.n_large

theorem m_le : (10 ^ 5 * P.m : ℝ) ≤ P.n := by nlinarith [P.mk_le, P.one_le_k, P.one_le_m]

theorem k_le : (10 ^ 5 * P.k : ℝ) ≤ P.n := by nlinarith [P.mk_le, P.one_le_k, P.one_le_m]

theorem n_pos : (0 : ℝ) < P.n := by linarith [P.m_le, P.one_le_m]

/-! ## Batch sizes -/

theorem r_succ (j : ℕ) : P.r (j + 1) = 2 * P.r j := by rw [r, r]; ring

theorem r_eq (j : ℕ) : P.r j = 2 ^ j * P.r 0 := by simp [r]

theorem le_r_zero : (P.n : ℝ) ≤ P.r 0 * (16 * P.m) := by
  rw [← div_le_iff₀ (by linarith [P.one_le_m]), r, pow_zero, one_mul]
  exact Nat.le_ceil _

theorem r_zero_le : (P.m * P.r 0 : ℝ) ≤ P.n / 16 + P.m := by
  have m : (0 : ℝ) < P.m := Nat.cast_pos.2 P.m_pos
  rw [r, pow_zero, one_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le m.le).trans_eq (by field_simp)

theorem r_pos (j : ℕ) : 0 < P.r j :=
  Nat.mul_pos (Nat.two_pow_pos j) (Nat.ceil_pos.2 (div_pos P.n_pos (by linarith [P.one_le_m])))

theorem exists_lt_r : ∃ j, P.n < P.r j :=
  ⟨P.n, P.r_eq P.n ▸ Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (P.r_pos 0))⟩

/-- The number of dials of each gate: it has those whose batch size is at most `n`. -/
def J : ℕ := Nat.find P.exists_lt_r

theorem lt_r_J : P.n < P.r P.J := Nat.find_spec P.exists_lt_r

theorem r_le (hj : j < P.J) : (P.r j : ℝ) ≤ P.n := Nat.cast_le.2 (not_lt.1 (Nat.find_min P.exists_lt_r hj))

theorem J_pos : 0 < P.J := Nat.pos_of_ne_zero fun h => by
  have : (P.n : ℝ) < P.r 0 := Nat.cast_lt.2 (h ▸ P.lt_r_J)
  linarith [P.r_zero_le, P.m_le, P.n_pos, le_mul_of_one_le_left (P.r 0).cast_nonneg P.one_le_m]

theorem J_le_L : P.J ≤ P.L := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 P.J_pos
  have last := (P.r_le (j := j) (by omega)).trans P.le_r_zero
  rw [P.r_eq j, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at last
  rw [L, le_logb_iff_pow_le one_lt_two (by linarith [P.one_le_m]), hj, pow_succ]
  linarith [le_of_mul_le_mul_left last (Nat.cast_pos.2 (P.r_pos 0))]

/-- Equation (3.2). -/
theorem geometric : ∑ j ∈ range P.J, √(P.r j / P.n) ≤ 7 / 2 := by
  have sums (N : ℕ) : ∑ j ∈ range (N + 1), √(P.r j / P.n) ≤ 7 / 2 * √(P.r N / P.n) := by
    induction N with
    | zero => rw [sum_range_one]; linarith [sqrt_nonneg (P.r 0 / P.n)]
    | succ N ih =>
      have ratio : 7 / 5 * √(P.r N / P.n) ≤ √(P.r (N + 1) / P.n) := by
        rw [r_succ, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) (sqrt_nonneg _)
      rw [sum_range_succ]
      linarith
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one.2 P.J_pos
  have last : √(P.r N / P.n) ≤ 1 := sqrt_le_one.2 ((div_le_one P.n_pos).2 (P.r_le (by omega)))
  rw [hN]
  linarith [sums N]

/-! ## Powers -/

theorem le_u (j : ℕ) : 600 * P.k * √(P.r j / P.n) + 160 * P.L ≤ P.u j := Nat.le_ceil _

theorem L_le_u (j : ℕ) : 160 * P.L ≤ P.u j := (le_add_of_nonneg_left (by positivity)).trans (P.le_u j)

theorem u_pos (j : ℕ) : (0 : ℝ) < P.u j := by linarith [P.L_le_u j, P.five_le_L]

theorem seven_le_u (j : ℕ) : 7 ≤ P.u j := by
  exact_mod_cast (by linarith [P.L_le_u j, P.five_le_L] : (7 : ℝ) ≤ P.u j)

/-- Equation (3.3): the total degree is a small fraction of `n`. -/
theorem total_degree : P.m * ∑ j ∈ range P.J, (P.u j : ℝ) ≤ 23 / 1000 * P.n := by
  have L := P.five_le_L
  have perGate : ∑ j ∈ range P.J, (P.u j : ℝ) ≤ (2261 * P.k : ℝ) := calc
    _ ≤ (∑ j ∈ range P.J, (600 * P.k * √(P.r j / P.n) + (160 * P.L + 1)) : ℝ) := sum_le_sum fun j _ =>
        (Nat.ceil_lt_add_one (add_nonneg (by positivity) (by linarith))).le.trans_eq (add_assoc _ _ _)
    _ = 600 * P.k * ∑ j ∈ range P.J, √(P.r j / P.n) + P.J * (160 * P.L + 1) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 600 * P.k * (7 / 2) + P.L * (160 * P.L + 1) := by grw [P.geometric, P.J_le_L]
    _ ≤ 2261 * P.k := by linarith [P.L_sq_le, P.L_le_k]
  linarith [mul_le_mul_of_nonneg_left perGate P.m.cast_nonneg, P.mk_le, P.n_pos]

/-- The exceptions in Lemma 3.3(b) have total probability less than one. -/
theorem exceptions : P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j < 1 := by
  have m : (0 : ℝ) < P.m := Nat.cast_pos.2 P.m_pos
  have each (j) : (2 / 5 : ℝ) ^ P.u j ≤ ((32 * P.m : ℝ) ^ 2)⁻¹ :=
    calc (2 / 5 : ℝ) ^ P.u j ≤ 2⁻¹ ^ P.u j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [inv_pow]
        refine inv_anti₀ (by positivity) ((logb_le_iff_le_pow one_lt_two (by positivity)).1 ?_)
        rw [logb_pow, ← L, Nat.cast_ofNat]
        linarith [P.L_le_u j, P.five_le_L]
  have dials : (P.J : ℝ) ≤ 32 * P.m := P.J_le_L.trans (logb_two_le_self (by positivity))
  calc P.m * ∑ j ∈ range P.J, (2 / 5 : ℝ) ^ P.u j ≤ P.m * (32 * P.m * ((32 * P.m : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => each j).trans ?_) m.le
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right dials (by positivity)
    _ = 1 / 32 := by field_simp
    _ < 1 := by norm_num

/-- The second term of the power keeps each share of the margin small. -/
theorem each_share (j : ℕ) : 40 / (P.u j : ℝ) ≤ 1 / (4 * P.L) := by
  rw [div_le_div_iff₀ (P.u_pos j) (by linarith [P.five_le_L])]
  linarith [P.L_le_u j]

/-- The first term keeps their sum small. -/
theorem total_share : ∑ j ∈ range P.J, P.r j * (40 / P.u j : ℝ) ≤ P.n / (4 * P.k) := by
  have n := P.n_pos
  have k : (0 : ℝ) < P.k := by linarith [P.one_le_k]
  have each (j) : P.r j * (40 / P.u j : ℝ) ≤ P.n / (15 * P.k) * √(P.r j / P.n) := by
    rw [← mul_div_assoc, div_le_iff₀ (P.u_pos j)]
    calc (P.r j * 40 : ℝ) = 40 * P.n * √(P.r j / P.n) ^ 2 := by rw [sq_sqrt (by positivity)]; field_simp
      _ = P.n / (15 * P.k) * √(P.r j / P.n) * (600 * P.k * √(P.r j / P.n)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [P.le_u j, P.five_le_L]) (by positivity)
  calc _ ≤ P.n / (15 * P.k) * ∑ j ∈ range P.J, √(P.r j / P.n) := by rw [mul_sum]; exact sum_le_sum fun j _ => each j
    _ ≤ P.n / (15 * P.k) * (15 / 4) := mul_le_mul_of_nonneg_left (by linarith [P.geometric]) (by positivity)
    _ = _ := by field_simp

end Parameters

end ParityThreshold
