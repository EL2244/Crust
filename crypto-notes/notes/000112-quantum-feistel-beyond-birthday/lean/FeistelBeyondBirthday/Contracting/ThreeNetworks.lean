import FeistelBeyondBirthday.Contracting
import Shared.LinearAlgebra.Estimates

/-! # The rows of Table 1

They have `g = 9 / 2` and four windows. Both rates are only a little below 1, but the bases fall like `(t / D) ^ 2`, so the first term of
each series dominates and the advantage is about `1 / D ^ 2`. -/

noncomputable section
namespace FeistelBeyondBirthday.Contracting
open Finset Real

theorem series_le_div_pow {first : ℕ} {rate slope D : ℝ} (h0 : 0 ≤ rate) (h1 : rate ≤ 9 / 10) (hs : 2 ≤ slope) (hD : 0 < D) :
    series first rate slope D ≤ (2 * first).factorial * (20 / D) ^ (2 * first) * 20 := by
  have geometric : ∑ t ∈ Icc first ⌊D⌋₊, (19 / 20 : ℝ) ^ t ≤ 20 :=
    (sum_pow_le_pow_div_one_sub (m := 0) (by norm_num) (by norm_num) (by simp)).trans (by norm_num)
  have base : 9 / 10 * exp (1 / 20) ≤ 19 / 20 := by linarith [exp_le_one_add_add_sq (x := 1 / 20) (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left geometric (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have le : t / D ≤ 1 := (div_le_one hD).2 ((Nat.le_floor_iff hD.le).1 (mem_Icc.1 ht).2)
  have pos : 0 ≤ t / D := by positivity
  have taylor := (div_le_iff₀ (by positivity)).1 (pow_div_factorial_le_exp (t * (1 / 20)) (by positivity) (2 * first))
  calc _ ≤ (9 / 10 * (t / D) ^ 2) ^ t := by
        gcongr
        simpa using rpow_le_rpow_of_exponent_ge' pos le zero_le_two hs
    _ ≤ (9 / 10) ^ t * (t / D) ^ (2 * first) := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos le (by have := mem_Icc.1 ht; omega)) (by positivity)
    _ = (9 / 10) ^ t * (t * (1 / 20)) ^ (2 * first) * (20 / D) ^ (2 * first) := by rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ (9 / 10) ^ t * (exp (t * (1 / 20)) * (2 * first).factorial) * (20 / D) ^ (2 * first) := by gcongr
    _ = (2 * first).factorial * (20 / D) ^ (2 * first) * (9 / 10 * exp (1 / 20)) ^ t := by
        rw [exp_nat_mul, mul_pow, ← mul_assoc, mul_assoc, mul_comm]
    _ ≤ _ := by gcongr

/-- What has to be checked for a row with `m` subnetworks and `2 ^ d` queries. A subnetwork has at most `2 ^ ρ` rounds, and its constant
factor for each plaintext is at most `2 ^ κ`. -/
theorem resists_of_row (b n m d ρ κ : ℕ) {s : ℕ} (hn : 0 < n := by norm_num) (hm : 0 < m := by norm_num)
    (queries : (b : ℝ) * (n - 9 / 2) = (d + 1 : ℕ) := by norm_num) (short : subnetworkRounds n 4 ≤ 2 ^ ρ := by decide)
    (long : (ρ : ℝ) ≤ b * (9 / 2) := by norm_num) (factor : (n + 1 : ℝ) * 2.72 ≤ 2 ^ κ := by norm_num)
    (failure : (2.72 : ℝ) * n * (16 * 2.72 * n ^ 3) ^ 3 / 2 ^ b ≤ 9 / 10 := by norm_num)
    (slope : 2 ≤ share n (9 / 2) * m - 1 := by norm_num [share])
    (bias : 2 + κ * m + ρ * (share n (9 / 2) * m) + b * (n + 2 + 9 / 2 - share n (9 / 2) * m * (9 / 2)) ≤ -1 := by norm_num [share])
    (advantage : 18 + m + s ≤ (d + 1) * 2 := by norm_num) :
    Resists (contracting b n (m * subnetworkRounds n 4)) (2 ^ d) (1 / 2 ^ s) := by
  have e : exp 1 ≤ 2.72 := exp_one_lt_d9.le.trans (by norm_num)
  have power (k : ℕ) (x : ℝ) : ((2 : ℝ) ^ k) ^ x = 2 ^ (k * x) := (rpow_natCast_mul zero_le_two k x).symm
  have hD : ((2 : ℝ) ^ b) ^ (n - 9 / 2 : ℝ) = 2 ^ (d + 1) := by rw [power, queries, rpow_natCast]
  have rate₁ : failureRate (2 ^ b) n (9 / 2) 4 ≤ 9 / 10 := by
    refine le_trans ?_ failure
    rw [failureRate, show (4 - ((4 : ℕ) - 2) * (9 / 2 - 2) : ℝ) = -1 by norm_num, rpow_neg_one, ← div_eq_mul_inv]
    gcongr
  have rate₂ : biasRate (2 ^ b) n (9 / 2) 4 m ≤ 9 / 10 := by
    refine le_trans ?_ ((rpow_le_rpow_of_exponent_le one_le_two bias).trans (by rw [rpow_neg_one]; norm_num))
    simp only [rpow_add two_pos, ← power, rpow_natCast, rpow_two, biasRate]
    gcongr
    · linarith
    · exact le_trans (by gcongr) factor
    · linarith
    · exact_mod_cast short
  -- Everything is a multiple of `x = 1 / D ^ 2`.
  obtain ⟨x, x0, hx, small⟩ : ∃ x : ℝ, 0 < x ∧ (20 / 2 ^ (d + 1)) ^ 2 = 400 * x ∧ 2 ^ 18 * 2 ^ m * x ≤ 1 / 2 ^ s := by
    refine ⟨1 / (2 ^ (d + 1)) ^ 2, by positivity, by rw [div_pow, mul_one_div]; norm_num, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add, ← pow_mul, one_mul]
    exact pow_le_pow_right₀ one_le_two advantage
  have sum₁ := series_le_div_pow (first := 1) (slope := (4 : ℕ) - 2) (D := 2 ^ (d + 1)) (by unfold failureRate; positivity) rate₁
    (by norm_num) (by positivity)
  have sum₂ := series_le_div_pow (first := 2) (D := 2 ^ (d + 1)) (by unfold biasRate; positivity) rate₂ slope (by positivity)
  rw [pow_mul, hx] at sum₁ sum₂
  have bound₁ : failureBound (2 ^ b) n (9 / 2) 4 ≤ 2 ^ 17 * x := by
    rw [failureBound, hD]
    rw [show Nat.factorial (2 * 1) = 2 from rfl] at sum₁
    push_cast at sum₁ ⊢
    linarith
  have bound₂ : biasBound (2 ^ b) n (9 / 2) 4 m ≤ (2 ^ m * (2 ^ 17 * x)) ^ 2 := by
    rw [biasBound, hD, mul_pow, pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [show Nat.factorial (2 * 2) = 24 from rfl] at sum₂
    push_cast at sum₂
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (by positivity)
  have m_le : (m : ℝ) * x ≤ 2 ^ m * x := mul_le_mul_of_nonneg_right (mod_cast Nat.lt_two_pow_self.le) x0.le
  have admissible : Admissible (2 ^ b) n (9 / 2) 4 := by
    refine ⟨hn, by norm_num, by norm_num, ?_, ?_⟩
    · rw [power]
      exact le_trans (by rw [rpow_natCast]; exact_mod_cast short) (rpow_le_rpow_of_exponent_le one_le_two long)
    · linarith [le_mul_of_one_le_left x0.le (Nat.one_le_cast.2 hm), div_le_self zero_le_one (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ s)]
  rw [contracting_eq_pi]
  refine (admissible.resists (by simp) hm le_rfl (fun _ => Law.kWiseUniform_unif _) (by positivity) bound₂).mono ?_
    (by linarith [mul_le_mul_of_nonneg_left bound₁ m.cast_nonneg])
  rw [hD, show (2 : ℝ) ^ (d + 1) = (2 ^ (d + 1) : ℕ) by simp, Nat.floor_natCast]
  simp [pow_succ]

theorem _root_.FeistelBeyondBirthday.three_networks : ThreeNetworks :=
  ⟨resists_of_row 48 8 14 167 7 5, resists_of_row 80 10 17 439 7 5, resists_of_row 230 21 43 3794 8 6⟩

end FeistelBeyondBirthday.Contracting
