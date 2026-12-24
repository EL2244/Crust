import Mathlib

/-! # The number of cells

Both lists of layouts have about `n ^ (1 / r)` cells. This number is far below any fixed power of `n` if `r` is large, and
always far above `log n`. -/

namespace SymmetricActions.Layouts
open Filter

variable {r : ℕ}

/-- The least number whose `r`-th power exceeds `n`. -/
def root (r n : ℕ) : ℕ := Nat.nthRoot r n + 1

theorem lt_root_pow (pos : r ≠ 0) (n : ℕ) : n < root r n ^ r := Nat.lt_pow_nthRoot_add_one pos n

theorem eventually_lt_root (pos : r ≠ 0) (c : ℕ) : ∀ᶠ n in atTop, c < root r n :=
  (eventually_ge_atTop (c ^ r)).mono fun _ le => Nat.lt_succ_of_le ((Nat.le_nthRoot_iff pos).2 le)

theorem eventually_mul_root_pow_le (r c : ℕ) : ∀ᶠ n in atTop, c * root (r + 1) n ^ r ≤ n := by
  filter_upwards [eventually_lt_root r.add_one_ne_zero (c * 2 ^ r + 1)] with n large
  unfold root at large ⊢
  calc _ ≤ c * (2 * Nat.nthRoot (r + 1) n) ^ r := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) r)
    _ = Nat.nthRoot (r + 1) n ^ r * (c * 2 ^ r) := by rw [mul_pow]; ring
    _ ≤ Nat.nthRoot (r + 1) n ^ (r + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n := Nat.pow_nthRoot_le (.inl r.add_one_ne_zero)

theorem eventually_pow_le_two_pow_root (pos : r ≠ 0) (c : ℕ) : ∀ᶠ n in atTop, n ^ c ≤ 2 ^ root r n := by
  filter_upwards [eventually_mul_root_pow_le r (((r + 1) * c) ^ r)] with n le
  rw [← mul_pow, ← Nat.le_nthRoot_iff pos] at le
  calc n ^ c ≤ ((2 ^ root (r + 1) n) ^ (r + 1)) ^ c :=
        Nat.pow_le_pow_left ((lt_root_pow r.add_one_ne_zero n).le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) c
    _ = 2 ^ ((r + 1) * c * root (r + 1) n) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.le_succ_of_le le)

/-- The tuples of `n / root r n` points can be listed in less than exponential time. -/
theorem eventually_pow_le_two_rpow (pos : r ≠ 0) (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w, root r n * w ≤ n → (n : ℝ) ^ (c * w) ≤ 2 ^ (δ * n) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  rw [div_lt_iff₀ (by positivity)] at hN
  filter_upwards [eventually_pow_le_two_pow_root pos (c * (N + 1))] with n le w small
  have whole : (n ^ (c * w)) ^ (N + 1) ≤ 2 ^ n :=
    calc _ = (n ^ (c * (N + 1))) ^ w := by rw [← pow_mul, ← pow_mul, mul_right_comm]
      _ ≤ (2 ^ root r n) ^ w := Nat.pow_le_pow_left le w
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos small
  refine le_of_pow_le_pow_left₀ N.add_one_ne_zero (by positivity) ?_
  calc _ ≤ (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast whole
    _ ≤ 2 ^ (δ * n * (N + 1 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; nlinarith [n.cast_nonneg (α := ℝ)])
    _ = _ := Real.rpow_mul_natCast zero_le_two _ _

/-- For large `r`, a few factors `root r n` do not lift `√n` above `n ^ e`. -/
theorem exists_sqrt_mul_root_le {e : ℝ} (half : 1 / 2 < e) (c j : ℕ) :
    ∃ r ≠ 0, ∀ᶠ n : ℕ in atTop, (Nat.sqrt n * (c * root r n ^ j) : ℕ) ≤ (n : ℝ) ^ e := by
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.2 half)
  refine ⟨j * (q + 1) + 1, Nat.add_one_ne_zero _, ?_⟩
  filter_upwards [eventually_mul_root_pow_le (j * (q + 1)) (c ^ (q + 1)), eventually_ge_atTop 1] with n le one
  have one : (1 : ℝ) ≤ n := by exact_mod_cast one
  have below {a i : ℕ} (h : a ^ (i + 1) ≤ n) : (a : ℝ) ≤ (n : ℝ) ^ ((i + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos a.cast_nonneg n.cast_nonneg (by positivity), Real.rpow_natCast]
    exact_mod_cast h
  rw [pow_mul, ← mul_pow] at le
  rw [Nat.cast_mul]
  refine (mul_le_mul (below (Nat.sqrt_le' n)) (below le) (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le one (by rw [one_div] at hq; push_cast; linarith)

end SymmetricActions.Layouts
