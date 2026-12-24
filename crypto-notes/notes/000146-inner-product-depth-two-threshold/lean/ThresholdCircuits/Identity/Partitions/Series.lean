import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Sums

/-!
# Two series

The sum of `v exp(-u v)` over all `v` is about `1 / u²`. The first `K` terms of `∑ 1 / k²` come within `1 / K` of its
value `π² / 6`.
-/

noncomputable section

namespace ThresholdCircuits.Identity

open Finset Real Filter

variable {u : ℝ}

theorem hasSum_mul_exp (hu : 0 < u) : HasSum (fun v : ℕ => v * exp (-(u * v))) (2 * cosh u - 2)⁻¹ := by
  have square : (1 - exp (-u)) ^ 2 = exp (-u) * (2 * cosh u - 2) := by
    rw [cosh_eq, exp_neg]; field_simp; ring
  have := hasSum_coe_mul_geometric_of_norm_lt_one (r := exp (-u)) (by simpa using hu)
  rw [square, div_mul_cancel_left₀ (exp_ne_zero _)] at this
  simpa only [← exp_nat_mul, mul_neg, mul_comm u] using this

/-- The sum of `v exp(-u v)` over `v < M`. -/
def expSum (M : ℕ) (u : ℝ) : ℝ := ∑ v ∈ range M, (v : ℝ) * exp (-(u * v))

theorem expSum_le (M : ℕ) (hu : 0 < u) : expSum M u ≤ (u ^ 2)⁻¹ :=
  (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_mul_exp hu)).trans <|
    inv_anti₀ (by positivity) (by linarith [one_add_sq_div_two_le_cosh u])

theorem le_expSum (hu : 0 < u) : ∀ᶠ M in atTop, (u ^ 2)⁻¹ - 1 ≤ expSum M u := by
  refine (hasSum_mul_exp hu).tendsto_sum_nat.eventually_const_le ?_
  have u2 := pow_pos hu 2
  have pos : 0 < 2 * cosh u - 2 := by linarith [one_add_sq_div_two_le_cosh u]
  have : cosh u * (1 - u ^ 2 / 2) ≤ 1 :=
    calc _ ≤ cosh u * exp (-(u ^ 2 / 2)) := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (cosh_pos u).le
      _ ≤ exp (u ^ 2 / 2) * exp (-(u ^ 2 / 2)) := mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq u) (exp_nonneg _)
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [sub_lt_comm, inv_sub_inv u2.ne' pos.ne', div_lt_one (mul_pos u2 pos)]
  linarith [mul_pos u2 pos]

/-- The sum of `1 / k²` over `1 ≤ k ≤ K`. -/
def invSquares (K : ℕ) : ℝ := ∑ k ∈ Icc 1 K, ((k : ℝ) ^ 2)⁻¹

theorem sum_inv_mul_sq (K : ℕ) (t : ℝ) : ∑ k ∈ Icc 1 K, ((t * k) ^ 2)⁻¹ = (t ^ 2)⁻¹ * invSquares K := by
  simp only [invSquares, mul_sum, mul_pow, mul_inv]

/-- The square root of `∑ 1 / k²`. -/
def ζ : ℝ := √(π ^ 2 / 6)

theorem hasSum_ζ_sq : HasSum (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) (ζ ^ 2) := by
  rw [ζ, sq_sqrt (by positivity)]
  simpa only [one_div] using hasSum_zeta_two

theorem invSquares_le (K : ℕ) : invSquares K ≤ ζ ^ 2 := sum_le_hasSum _ (fun _ _ => by positivity) hasSum_ζ_sq

theorem ζ_sq_le {K : ℕ} (hK : 0 < K) : ζ ^ 2 ≤ invSquares K + (K : ℝ)⁻¹ := by
  refine hasSum_le_of_sum_le hasSum_ζ_sq fun s => ?_
  rw [invSquares, ← sum_insert_zero (s := Icc 1 K) (a := 0) (by simp), ← sum_filter_add_sum_filter_not s (· ≤ K)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun k => by simp only [mem_filter, mem_insert, mem_Icc]; omega)
    fun _ _ _ => by positivity) (sum_inv_sq_le_inv hK fun _ h => not_le.1 (mem_filter.1 h).2)

theorem one_le_ζ : 1 ≤ ζ := one_le_sqrt.2 (by nlinarith [pi_gt_three])

theorem ζ_pos : 0 < ζ := one_pos.trans_le one_le_ζ

theorem ζ_le_two : ζ ≤ 2 := (sqrt_le_left two_pos.le).2 (by nlinarith [pi_pos, pi_le_four])

end ThresholdCircuits.Identity
