import Vrf.Math.Edges.Parity
/-! # The values of `α²` -/
noncomputable section
namespace Vrf.Math.Edges
open Finset Real

theorem excess_le {a r x e : ℝ} (ha : 1.4 ≤ a) (r0 : 0 ≤ r) (hr : a * (2 * 3.14159265358979323847) ≤ r ^ 2) (x0 : 0 ≤ x)
    (hx : x ≤ 3.14159265358979323846 ^ 2 * a / 2 - 1 / (2 * a))
    (he : 2 * r ≤ e * (1 - 1 / 10 ^ 15) * ∑ i ∈ range 40, x ^ i / i.factorial) : excess a ≤ e := by
  have a0 : 0 < a := by linarith
  have p2 : 3.14159265358979323846 ^ 2 ≤ π ^ 2 := by gcongr; exact pi_gt_d20.le
  set c := π ^ 2 * a / 2 with hc
  have c7 : 6.875 ≤ c := by rw [hc]; nlinarith
  have q : exp (-(8 * c)) ≤ 1 / 10 ^ 15 := by
    have := pow_div_factorial_le_exp (x := 55) (by norm_num) 20
    have h2 : exp 55 ≤ exp (8 * c) := by gcongr; linarith
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num [Nat.factorial]) (this.trans h2))
  have geo := (hasSum_geometric_of_lt_one (r := 1 / 10 ^ 15) (by norm_num) (by norm_num)).mul_left (exp (-c))
  have sum : ∑' k : ℕ, exp (-(π ^ 2 * a * (2 * k + 1) ^ 2 / 2)) ≤ exp (-c) * (1 - 1 / 10 ^ 15)⁻¹ := by
    refine hasSum_le (fun k => ?_) (summable_odd a0).hasSum geo
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le q k) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    have : (k : ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ c by linarith)
    rw [show π ^ 2 * a * (2 * k + 1) ^ 2 / 2 = c * (2 * k + 1) ^ 2 by rw [hc]; ring]
    nlinarith
  have root : √a * √(2 * π) ≤ r := by
    rw [← sqrt_mul a0.le, sqrt_le_left r0]
    nlinarith [pi_lt_d20]
  have ex : ∑ i ∈ range 40, x ^ i / i.factorial ≤ exp (c - 1 / (2 * a)) :=
    (sum_le_exp_of_nonneg x0 40).trans (by gcongr; rw [hc]; nlinarith)
  have s0 : 0 ≤ ∑ i ∈ range 40, x ^ i / i.factorial := by positivity
  have e0 : 0 ≤ e * (1 - 1 / 10 ^ 15) := by
    by_contra h
    have s1 : 0 < ∑ i ∈ range 40, x ^ i / i.factorial :=
      sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
    nlinarith [mul_pos (neg_pos.2 (not_le.1 h)) s1]
  have he' := he.trans (mul_le_mul_of_nonneg_left ex e0)
  calc excess a ≤ 2 * r * exp (1 / (2 * a)) * (exp (-c) * (1 - 1 / 10 ^ 15)⁻¹) := by
        unfold excess
        rw [mul_assoc 2]
        gcongr
    _ ≤ e * (1 - 1 / 10 ^ 15) * exp (c - 1 / (2 * a)) * exp (1 / (2 * a)) * (exp (-c) * (1 - 1 / 10 ^ 15)⁻¹) := by gcongr
    _ = e := by
        rw [exp_sub, exp_neg]; field_simp

theorem numbers : Numbers :=
  ⟨excess_le (r := 2.9835368712408) (x := 6.6382869110356) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [sum_range_succ, range_zero, sum_empty]; norm_num [Nat.factorial]),
    excess_le (r := 3.1311581594166) (x := 7.37972758023) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [sum_range_succ, range_zero, sum_empty]; norm_num [Nat.factorial])⟩
end Vrf.Math.Edges
