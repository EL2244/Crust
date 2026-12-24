import Shared.LinearAlgebra.Binomial
/-!
# The head start

The numbers `b_i` let the points of one set fall independently, without asking that they differ. Loose points must also avoid
each other, so the product of the `b_i` exceeds the probability for loose points by a factor `exp (m / 2)`. This is inequality
(3.1) together with the estimate in the proof of Corollary 3.2, for one orbit.
-/
open Finset
open Real (exp)

namespace MirrorTheory
variable {N : ℕ}

/-- One set of `n` points, when `σ` points are covered already. -/
theorem head_start_step (hN : 0 < N) {σ : ℕ} (hσ : σ ≤ N) (n : ℕ) :
    exp (n * (n - 1) / N / 2) * ((N - σ).descFactorial n / (N : ℝ) ^ n) ≤ (1 - σ / N : ℝ) ^ n := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have fewer : ((N - σ).descFactorial n : ℝ) * N ^ n ≤ N.descFactorial n * ((N - σ : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.descFactorial_mul_pow_le (N.sub_le σ) n
  rw [one_sub_div pos.ne', ← Nat.cast_sub hσ, div_pow, ← le_inv_mul_iff₀ (Real.exp_pos _), ← Real.exp_neg, div_div,
    mul_comm (N : ℝ)]
  calc (N - σ).descFactorial n / (N : ℝ) ^ n ≤ N.descFactorial n / (N : ℝ) ^ n * (((N - σ : ℕ) : ℝ) ^ n / N ^ n) := by
        rw [div_mul_div_comm, ← mul_div_mul_right _ _ (pow_pos pos n).ne']
        exact div_le_div_of_nonneg_right fewer (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (N.descFactorial_div_pow_le_exp n) (by positivity)

theorem sum_range_succ_eq_add_sum_Icc {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ range (k + 1), f j = f 0 + ∑ j ∈ Icc 1 k, f j := by
  rw [sum_range_eq_add_Ico f k.add_one_pos, Ico_add_one_right_eq_Icc]

/-- Sets of `n 1, …, n k` points, when `n 0` values are forbidden. -/
theorem head_start (hN : 0 < N) (n : ℕ → ℕ) {k : ℕ} (room : ∑ j ∈ range (k + 1), n j ≤ N) :
    exp ((∑ i ∈ Icc 1 k, (n i : ℝ) * (n i - 1)) / N / 2) *
        ((N - n 0).descFactorial (∑ i ∈ Icc 1 k, n i) / (N : ℝ) ^ ∑ i ∈ Icc 1 k, n i) ≤
      ∏ i ∈ Icc 1 k, (1 - (∑ j ∈ range i, n j : ℕ) / N : ℝ) ^ n i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have room : ∑ j ∈ range (k + 1), n j ≤ N := by rw [sum_range_succ] at room; omega
    rw [prod_Icc_succ_top k.succ_pos]
    refine (mul_le_mul (ih room) (head_start_step hN room _) (by positivity) ((ih room).trans' (by positivity))).trans_eq' ?_
    rw [sum_Icc_succ_top k.succ_pos, sum_Icc_succ_top k.succ_pos, sum_range_succ_eq_add_sum_Icc, add_div, add_div, Real.exp_add,
      ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right _ (n (k + 1))), Nat.add_sub_cancel_left, Nat.sub_sub, Nat.cast_mul]
    ring

end MirrorTheory
