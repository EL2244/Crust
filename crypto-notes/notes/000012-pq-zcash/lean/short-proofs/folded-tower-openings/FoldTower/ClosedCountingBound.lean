import FoldTower.TowerDefinitions
/-! The closed form of the counting bound. -/
open Finset
namespace FoldTowerTests

lemma sums (β c : ℝ) (m : ℕ) : ∑ j ∈ range (m + 1), (β - j) * (c - j) =
    c * ((m + 1) * (β - m / 2)) - m * (m + 1) * (3 * β - 2 * m - 1) / 6 := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma tri (ω : ℕ) : 2 * ∑ i ∈ range ω, (ω - i) = ω * (ω + 1) := by
  induction ω with
  | zero => simp
  | succ m ih => rw [sum_range_succ']; simp only [Nat.add_sub_add_right, mul_add, ih, Nat.sub_zero]; ring

theorem closed_form {n k a ω : ℕ} (k2 : 2 ≤ k) (kn : k ≤ n) (w1 : 1 ≤ ω)
    (ha : (1 + 1 / (2 * ω)) * √(n * (k - 1)) ≤ a) {χ : ℝ} (hχ : χ = (ω + 1 / 2) * √(n / (k - 1))) :
    χ ≤ ω * a / (k - 1) ∧ Star n k a ω (⌈χ⌉₊ - 1) ⌈χ ^ 2 / 3⌉₊ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hχ ha ⊢
  have d0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have dn : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
  have n0 : (0 : ℝ) < n := d0.trans_le dn
  have w0 : (1 : ℝ) ≤ ω := by exact_mod_cast w1
  have h : χ * d ≤ ω * a := by
    have e : √(n * d) = √(n / d) * d := by
      rw [show (n * d : ℝ) = n / d * d ^ 2 by field_simp, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq d0.le]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    rw [e, hχ]; field_simp
  refine ⟨(le_div_iff₀ d0).2 h, ?_⟩
  have b1 : ω + 1 / 2 ≤ χ := by
    rw [hχ]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 ((one_le_div d0).2 dn))
  have b0 : 0 < χ := by linarith
  have b2 : d * χ ^ 2 = (ω + 1 / 2) ^ 2 * n := by
    rw [hχ, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨m, hm⟩ : ∃ m, ⌈χ⌉₊ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.ceil_pos.2 b0)).symm⟩
  have m1 : (m : ℝ) < χ := Nat.lt_ceil.1 (by omega)
  have m2 : χ ≤ m + 1 := by exact_mod_cast Nat.ceil_le.1 hm.le
  have H2 := Nat.le_ceil (χ ^ 2 / 3)
  rw [hm, Nat.add_sub_cancel]
  generalize ⌈χ ^ 2 / 3⌉₊ = H at H2
  clear hχ ha
  have q : χ < H + 1 := by nlinarith [sq_nonneg (χ - 3 / 2)]
  have a1 : ω < m + 1 := by exact_mod_cast (show (ω : ℝ) < m + 1 by linarith)
  have a2 : m < H + 1 := by exact_mod_cast m1.trans q
  have a3 : d * m < ω * a := by exact_mod_cast (show (d * m : ℝ) < ω * a by nlinarith)
  refine ⟨w1, by omega, by omega, by omega, a3, ?_⟩
  have key : (d : ℝ) * ∑ j ∈ range (m + 1), (χ - j) * (H + 1 - j) ≤
      (∑ j ∈ range (m + 1), (ω * a - (d + 1 - 1) * j) * (H + 1 - j) : ℕ) := by
    rw [mul_sum, Nat.cast_sum]
    refine sum_le_sum fun j hj => ?_
    have j1 : j ≤ m := Nat.le_of_lt_succ (mem_range.1 hj)
    have j2 : (j : ℝ) ≤ m := by exact_mod_cast j1
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub ((Nat.mul_le_mul_left d j1).trans a3.le),
      Nat.cast_sub (by omega), ← mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have up : 2 * ∑ i ∈ range ω, (ω - i) * (H + 1 - i) ≤ ω * (ω + 1) * (H + 1) := by
    rw [← tri, mul_assoc, sum_mul]
    exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  generalize ∑ i ∈ range ω, (ω - i) * (H + 1 - i) = S at up ⊢
  have up' : (2 * S : ℝ) ≤ ω * (ω + 1) * (H + 1) := by exact_mod_cast up
  rw [← Nat.cast_lt (α := ℝ)]
  refine lt_of_lt_of_le ?_ key
  rw [sums]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have H0 : (0 : ℝ) < H + 1 := by positivity
  have s1 : (χ ^ 2 + χ) / 2 ≤ (m + 1) * (χ - m / 2) := by nlinarith
  have s2 : m * (m + 1) * (3 * χ - 2 * m - 1) / 6 ≤ χ ^ 3 / 6 := by
    have := mul_nonneg m0 (sq_nonneg (χ - m - 1 / 2))
    have := pow_nonneg (sub_nonneg.2 m1.le) 3
    nlinarith
  have s3 : χ ^ 3 / 6 ≤ (H + 1) * (χ / 2) := by nlinarith [mul_le_mul_of_nonneg_left H2 b0.le]
  have s4 := mul_le_mul_of_nonneg_left s1 H0.le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (show (H + 1) * (χ ^ 2 / 2) ≤ _ by linarith) d0.le)
  rw [show d * ((H + 1) * (χ ^ 2 / 2)) = (H + 1) * (d * χ ^ 2) / 2 by ring, b2]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left up' n0.le, mul_pos H0 n0]
end FoldTowerTests
