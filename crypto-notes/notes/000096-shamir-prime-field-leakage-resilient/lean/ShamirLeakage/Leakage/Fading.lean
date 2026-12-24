import ShamirLeakage.Background.LargeK
import ShamirLeakage.Relations.Few

/-! # Subexponentially many terms, each exponentially small, add up to little -/

namespace ShamirLeakage.Resilience

open Finset Real

/-- The hypothesis of the paper's theorems holds for `k` large. -/
theorem forLargeK_log (a : ℕ) : ForLargeK fun d K k => ∀ C : ℝ, C ≤ K → C * 2 ^ (a * d) ≤ logb 2 k := by
  refine (ForLargeK.le fun d K => 2 ^ (K * (2 ^ a) ^ d)).mono fun d K k large C le => ?_
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 (lt_of_lt_of_le (by positivity) large)
  calc C * 2 ^ (a * d) ≤ (K * (2 ^ a) ^ d : ℕ) := by rw [pow_mul]; push_cast; gcongr
    _ ≤ _ := (le_logb_iff_pow_le one_lt_two pos).2 (by exact_mod_cast large)

theorem one_le_steps {n k d : ℕ} (pos : 1 ≤ n) (steps : 9 * n ≤ d * k) : 1 ≤ d :=
  Nat.pos_of_ne_zero (by rintro rfl; omega)

variable {k : ℕ}

theorem few_add_one_le (hk : 1 ≤ k) : few k + 1 ≤ few k ^ 2 := by
  have : 1 + 1 ≤ few k :=
    le_trans (by gcongr; exact one_le_rpow (Nat.one_le_cast.2 hk) (by norm_num)) (add_one_le_exp _)
  nlinarith

/-- If each of few relations involves `β k` shares, and each share costs a factor `c`, then the base of their total is
little more than `c ^ β`. -/
theorem sum_pow_le {M r : ℕ} {c β σ : ℝ} {w : Fin r → ℕ} (hM : 0 < M) (large : (2 * (2 * M)) ^ 3 ≤ k) (hr : r ≤ few k)
    (half : 1 / 2 ≤ c) (one : c ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (long : ∀ j, β * k ≤ w j)
    (le : 1 - β * (1 - c) + (M : ℝ)⁻¹ ≤ σ) : 2⁻¹ ^ k + ∑ j, c ^ w j ≤ σ ^ k := by
  set ρ := 1 - β * (1 - c) with hρ
  have pos : 0 < c := by linarith
  have lower : 2⁻¹ ≤ ρ := by nlinarith
  have upper : ρ ≤ 1 := by nlinarith
  have nonneg : 0 ≤ ρ := le_trans (by norm_num) lower
  have small : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
  have each (j : Fin r) : c ^ w j ≤ ρ ^ k :=
    calc c ^ w j ≤ (c ^ β) ^ k := by
          rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul pos.le]
          exact rpow_le_rpow_of_exponent_ge pos one (long j)
      _ ≤ ρ ^ k := by
        have := geom_mean_le_arith_mean2_weighted hβ (sub_nonneg.2 hβ') pos.le zero_le_one (by ring)
        rw [one_rpow] at this
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have count : few k ^ 2 ≤ (1 + (M : ℝ)⁻¹) ^ k := by
    have bernoulli := one_add_mul_le_pow (a := (M : ℝ)⁻¹) (by linarith) M
    rw [mul_inv_cancel₀ (by positivity), one_add_one_eq_two] at bernoulli
    refine le_of_pow_le_pow_left₀ hM.ne' (by positivity) ?_
    rw [← pow_mul, ← pow_mul, pow_mul' _ k]
    exact (few_pow_le large).trans (pow_le_pow_left₀ zero_le_two bernoulli k)
  have := few_add_one_le (k := k) (lt_of_lt_of_le (by positivity) large)
  calc _ ≤ ρ ^ k + ∑ _j : Fin r, ρ ^ k :=
        add_le_add (pow_le_pow_left₀ (by norm_num) lower k) (sum_le_sum fun j _ => each j)
    _ = (r + 1) * ρ ^ k := by simp; ring
    _ ≤ (1 + (M : ℝ)⁻¹) ^ k * ρ ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ σ ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) k

theorem pow_le_exp {x y : ℝ} (nonneg : 0 ≤ x) (le : x ≤ 1 - y⁻¹) (k : ℕ) : x ^ k ≤ exp (-k / y) :=
  calc x ^ k ≤ exp (-y⁻¹) ^ k := pow_le_pow_left₀ nonneg (by linarith [add_one_le_exp (-y⁻¹)]) k
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

end ShamirLeakage.Resilience
