import Shared.LinearAlgebra.Binomial

/-! # Binomial coefficients of low level

The coefficient `C(t, k)` is large when `1 ≤ k ≤ t / 4`: its square outweighs the effect of enlarging `t` by a factor
of up to about 3. These are the consequences of the paper's (9) that the proof uses. -/

namespace GroupDiameter

variable {n t t' k : ℕ}

/-- Two binomial coefficients can be compared factor by factor. -/
theorem choose_le_pow_mul_choose {c : ℕ} (h : ∀ i < k, t' - i ≤ c * (t - i)) : t'.choose k ≤ c ^ k * t.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_right ?_ k.succ_pos
    calc t'.choose (k + 1) * (k + 1) = t'.choose k * (t' - k) := Nat.choose_succ_right_eq ..
      _ ≤ c ^ k * t.choose k * (c * (t - k)) := Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h k (by omega))
      _ = c ^ (k + 1) * t.choose (k + 1) * (k + 1) := by rw [mul_assoc (c ^ (k + 1)), Nat.choose_succ_right_eq]; ring

theorem four_pow_le_choose (hk : 1 ≤ k) (hkt : 4 * k ≤ t) : 4 ^ k ≤ t.choose k := by
  have : (4 : ℝ) ≤ t / k := (le_div_iff₀ (by exact_mod_cast hk)).2 (by exact_mod_cast hkt)
  exact_mod_cast (pow_le_pow_left₀ (by norm_num) this k).trans (Nat.div_pow_le_choose (by omega))

theorem mul_two_pow_le_choose (hk : 1 ≤ k) (hkt : 4 * k ≤ t) : t * 2 ^ k ≤ 2 * t.choose k := by
  induction k, hk using Nat.le_induction with
  | base => simp [mul_comm]
  | succ k _ ih =>
    refine Nat.le_of_mul_le_mul_right ?_ k.succ_pos
    calc t * 2 ^ (k + 1) * (k + 1) = t * 2 ^ k * (2 * (k + 1)) := by ring
      _ ≤ 2 * t.choose k * (t - k) := Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = 2 * t.choose (k + 1) * (k + 1) := by rw [mul_assoc, mul_assoc, Nat.choose_succ_right_eq]

theorem self_le_choose (hk : 1 ≤ k) (hkt : 4 * k ≤ t) : t ≤ t.choose k := by
  have := (Nat.mul_le_mul_left t (Nat.pow_le_pow_right two_pos hk)).trans (mul_two_pow_le_choose hk hkt)
  omega

/-- For the doubling theorem, where `t` grows by less than half. -/
theorem mul_choose_le_choose_sq (hk : 1 ≤ k) (hkt : 4 * k ≤ t) (ht' : 2 * t' ≤ 3 * t) :
    t * t'.choose k ≤ 2 * t.choose k ^ 2 :=
  calc t * t'.choose k ≤ t * (2 ^ k * t.choose k) :=
        Nat.mul_le_mul_left t (choose_le_pow_mul_choose fun i hi => by omega)
    _ ≤ 2 * t.choose k * t.choose k := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (mul_two_pow_le_choose hk hkt)
    _ = 2 * t.choose k ^ 2 := by ring

/-- For the whole group, where `t` grows from `n / 3` to `n`. -/
theorem choose_le_choose_third_sq (hn : 24 ≤ n) (hk : 1 ≤ k) (hkt : 4 * k ≤ n / 3) :
    n.choose k ≤ (n / 3).choose k ^ 2 :=
  calc n.choose k ≤ 4 ^ k * (n / 3).choose k := choose_le_pow_mul_choose fun i hi => by omega
    _ ≤ (n / 3).choose k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (four_pow_le_choose hk hkt)

end GroupDiameter
