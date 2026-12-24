import StatisticalDifference.Idea.Series
import StatisticalDifference.UpperBound.Lagrange

/-!
# Extracting the moments by interpolation (Lemma 6.2)

For small `λ`, the function `φ (λ x)` is very nearly a polynomial of degree `K` in `λ ^ 2`, whose coefficients are multiples
of the even powers of `x`. Interpolating at the levels `λ = j / (64 K)` recovers them. The weights grow like `512 ^ K`, but
the tail of the series shrinks like `4096 ^ (-K)`.
-/

noncomputable section
namespace StatisticalDifference
open Finset Polynomial

variable {K D : ℕ} {x : ℝ} {a : ℕ → ℚ}

/-- Interpolation isolates one term of the series. -/
theorem abs_sum_lagrangeCoeff_mul_φ_sub_le (pos : 0 < K) {k : ℕ} (le : k ≤ K) (hx : |x| ≤ 1) :
    |∑ j : Fin (K + 1), lagrangeCoeff K j k * φ ((j : ℕ) / K * (x / 64)) - φCoeff k * (x / 64) ^ (2 * k)| ≤ 1 / 8 ^ K := by
  have head : ∑ j : Fin (K + 1), lagrangeCoeff K j k * ∑ i ∈ range (K + 1), φCoeff i * ((j : ℕ) / K * (x / 64)) ^ (2 * i) =
      φCoeff k * (x / 64) ^ (2 * k) := calc
    _ = ∑ i ∈ range (K + 1), φCoeff i * (x / 64) ^ (2 * i) *
        ∑ j : Fin (K + 1), lagrangeCoeff K j k * ((j : ℕ) / K : ℝ) ^ (2 * i) := by
      simp only [mul_sum, mul_pow]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl)
    _ = _ := by
      rw [sum_congr rfl fun i hi => by rw [sum_lagrangeCoeff pos (Nat.le_of_lt_succ (mem_range.1 hi))]]
      simp [Nat.lt_succ_of_le le]
  have tail (j : Fin (K + 1)) :
      |φ ((j : ℕ) / K * (x / 64)) - ∑ i ∈ range (K + 1), φCoeff i * ((j : ℕ) / K * (x / 64)) ^ (2 * i)| ≤ 1 / 4096 ^ K := by
    have small : |(j : ℕ) / K * (x / 64)| ≤ 1 / 64 := by
      rw [abs_mul, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (Nat.cast_le.2 j.is_le) K.cast_nonneg)).trans (by linarith)
    generalize (j : ℕ) / K * (x / 64) = y at small
    have square : y ^ 2 ≤ 1 / 4096 := ((sq_abs y).ge.trans (pow_le_pow_left₀ (abs_nonneg y) small 2)).trans_eq (by norm_num)
    refine (abs_φ_sub_sum_le (by linarith) _).trans ?_
    rw [pow_mul, ← one_div_pow]
    exact (pow_le_pow_of_le_one (sq_nonneg y) (by linarith) K.le_succ).trans (pow_le_pow_left₀ (sq_nonneg y) square K)
  rw [← head, ← sum_sub_distrib]
  calc _ ≤ ∑ j, |(lagrangeCoeff K j k : ℝ)| * (1 / 4096 ^ K) := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (tail j) (abs_nonneg _)
    _ ≤ 512 ^ K * (1 / 4096 ^ K) :=
        (sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right (sum_abs_lagrangeCoeff_le pos k) (by positivity))
    _ = 1 / 8 ^ K := by
        rw [mul_one_div, ← div_pow, ← one_div_pow]
        norm_num

/-- The multiple of the isolated term that gives `a k * x ^ (2 * (k + 1)) / ln 2`. -/
def termWeight (a : ℕ → ℚ) (k : ℕ) : ℚ := a k * ((2 * k + 2) * (2 * k + 1) * 4096 ^ (k + 1) : ℕ)

theorem termWeight_mul (a : ℕ → ℚ) (k : ℕ) (x : ℝ) :
    termWeight a k * (φCoeff (k + 1) * (x / 64) ^ (2 * (k + 1))) = a k * x ^ (2 * (k + 1)) / Real.log 2 := by
  have := Real.log_two_pos
  rw [termWeight, φCoeff_succ, div_pow, pow_mul (64 : ℝ), show (64 : ℝ) ^ 2 = 4096 by norm_num]
  push_cast
  field_simp

/-- The rational numbers `w_j / ln 2` of Lemma 6.2, for the polynomial `∑ k < D, a k * x ^ (2 * (k + 1))`. -/
def levelWeight (a : ℕ → ℚ) (D K : ℕ) (j : Fin (K + 1)) : ℚ := ∑ k ∈ range D, termWeight a k * lagrangeCoeff K j (k + 1)

variable (bounded : ∀ x : ℝ, |x| ≤ 1 → |∑ k ∈ range D, a k * x ^ (2 * (k + 1))| ≤ 1) (many : 19 * D < K)
include bounded many

theorem sum_abs_termWeight_le : ∑ k ∈ range D, |(termWeight a k : ℝ)| ≤ 2 ^ K := by
  have each (k) (hk : k ∈ range D) : |(termWeight a k : ℝ)| ≤ 1 * 3 ^ (2 * D) * (2 ^ D * 2 ^ D * 4096 ^ D : ℕ) := by
    have lt := mem_range.1 hk
    have coefficient := abs_coeff_le_mul_three_pow (p := ∑ k ∈ range D, C (a k : ℝ) * X ^ (2 * (k + 1))) (n := 2 * D) (M := 1)
      (natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le ..).trans (by have := mem_range.1 hi; omega))
      (fun x hx => by simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using bounded x hx) (2 * (k + 1))
    rw [finsetSum_coeff, sum_eq_single_of_mem k hk fun i _ ne => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)], coeff_C_mul_X_pow,
      ite_eq_left rfl] at coefficient
    have linear : 2 * k + 2 ≤ 2 ^ D :=
      le_trans (by have := k.lt_two_pow_self; omega : _ ≤ 2 ^ (k + 1)) (Nat.pow_le_pow_right two_pos lt)
    rw [termWeight, Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul coefficient (Nat.cast_le.2 (Nat.mul_le_mul (Nat.mul_le_mul linear (by omega))
      (Nat.pow_le_pow_right (by norm_num) lt))) (Nat.cast_nonneg _) (by positivity)
  have total : D * (1 * 3 ^ (2 * D) * (2 ^ D * 2 ^ D * 4096 ^ D)) ≤ 2 ^ K := by
    refine (Nat.mul_le_mul_right _ D.lt_two_pow_self.le).trans (le_trans ?_ (Nat.pow_le_pow_right two_pos many.le))
    simp only [one_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) D
  refine (sum_le_sum each).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact_mod_cast total

private theorem abs_sum_termWeight_mul_le {y : ℕ → ℝ} {b : ℝ} (b0 : 0 ≤ b) (le : ∀ k < D, |y k| ≤ b) :
    |∑ k ∈ range D, termWeight a k * y k| ≤ 2 ^ K * b :=
  ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun k hk =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (le k (mem_range.1 hk)) (abs_nonneg _)))).trans
    ((sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right (sum_abs_termWeight_le bounded many) b0))

/-- **Lemma 6.2**, the size of the weights. -/
theorem abs_levelWeight_le (j : Fin (K + 1)) : |(levelWeight a D K j : ℝ)| ≤ 2 ^ K * 512 ^ K := by
  rw [levelWeight]
  push_cast
  exact abs_sum_termWeight_mul_le bounded many (by positivity) fun k _ =>
    (single_le_sum (f := fun j => |(lagrangeCoeff K j (k + 1) : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (sum_abs_lagrangeCoeff_le (by omega) _)

/-- **Lemma 6.2.** An even polynomial that is bounded by 1 and vanishes at 0, divided by `ln 2`, is approximated to within
`2⁻ᴷ` by a rational combination of `K + 1` levels. -/
theorem abs_sum_levelWeight_mul_φ_sub_le (hx : |x| ≤ 1) :
    |∑ j : Fin (K + 1), levelWeight a D K j * φ ((j : ℕ) / K * (x / 64)) -
      (∑ k ∈ range D, a k * x ^ (2 * (k + 1))) / Real.log 2| ≤ 1 / 2 ^ K := calc
  _ = |∑ k ∈ range D, termWeight a k * (∑ j : Fin (K + 1), lagrangeCoeff K j (k + 1) * φ ((j : ℕ) / K * (x / 64)) -
      φCoeff (k + 1) * (x / 64) ^ (2 * (k + 1)))| := by
    simp only [levelWeight, Rat.cast_sum, Rat.cast_mul, mul_sub, termWeight_mul, sum_sub_distrib, sum_div, sum_mul, mul_sum,
      mul_assoc]
    rw [sum_comm]
  _ ≤ 2 ^ K * (1 / 8 ^ K) := abs_sum_termWeight_mul_le bounded many (by positivity) fun k lt =>
    abs_sum_lagrangeCoeff_mul_φ_sub_le (by omega) (by omega) hx
  _ ≤ 1 / 2 ^ K := by
    rw [mul_one_div, ← div_pow, ← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) K

end StatisticalDifference
