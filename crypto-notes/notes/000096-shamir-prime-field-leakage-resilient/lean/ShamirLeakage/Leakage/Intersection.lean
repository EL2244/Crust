import ShamirLeakage.Leakage.ManyParties
import ShamirLeakage.Leakage.ProductSets

/-!
# Some polynomial passes through any dense sets

A product of sets of constant density has density `2 ^ (-O(k))`, so by Theorem 8.6 a random codeword lies in it with
positive probability.
-/

namespace ShamirLeakage

open Filter Finset Real Resilience

theorem polynomial_intersection : PolynomialIntersection := by
  intro α μ hα hμ
  obtain ⟨a, even⟩ := product_sets
  obtain ⟨d, c, -, hc, ample⟩ := eventually_ample a (lt_min hα one_pos)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hμ (by norm_num : (2⁻¹ : ℝ) < 1)
  filter_upwards [ample, eventually_le_mul_log hc 1, eventually_le_mul_log hc (N * d)]
    with n ample one log p _ hp z hz A thick
  obtain ⟨k, dealer, ample⟩ := ample ⌈min α 1 * n⌉₊ 0 (by simpa using Nat.le_ceil _)
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 ample.pos
  have rate : k < min α 1 * n := Nat.lt_ceil.1 (by omega)
  have le : k ≤ n := by exact_mod_cast rate.le.trans (mul_le_of_le_one_left n.cast_nonneg (min_le_right _ _))
  have dense : 2 ^ (-(c * logb 2 n * k)) ≤ ∏ i, (#(A i) / p : ℝ) :=
    calc _ ≤ (2⁻¹ : ℝ) ^ (N * (d * k)) := by
          rw [half_pow_eq_rpow, ← mul_assoc]
          exact rpow_le_rpow_of_exponent_le one_le_two
            (by push_cast; linarith [mul_le_mul_of_nonneg_right log hk.le])
      _ ≤ 2⁻¹ ^ (N * n) := half_pow_le_iff.2 (Nat.mul_le_mul_left N (by have := ample.steps; omega))
      _ = ∏ _i : Fin n, 2⁻¹ ^ N := by rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          hN.le.trans ((le_div_iff₀ (Nat.cast_pos.2 (by omega))).2 (thick i))
  have close := even n k d _ ample.pos le ample.steps one ample.large p hp z 1 0 hz (fun _ => one_ne_zero) A dense
  have small : exp (-k / (3 * 16 ^ (c * logb 2 n))) < 1 :=
    exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have possible : 0 < (grsCoset k z 1 0).pr fun x => ∀ i, x i ∈ A i := by
    linarith [(abs_le.1 close).1, mul_lt_mul_of_pos_right small (lt_of_lt_of_le (by positivity) dense)]
  rw [grsCoset_eq, Law.pr_map] at possible
  obtain ⟨f, hf, mem⟩ := Law.pr_pos_iff.1 possible
  exact ⟨f, (Nat.cast_le.2 (natDegree_le_of_mem_degreeLT (mem_support_randomPoly.1 hf))).trans_lt
    (rate.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) n.cast_nonneg)), by simpa using mem⟩

end ShamirLeakage
