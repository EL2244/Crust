import Shared.Probability.Entropy.Binary

/-! # Three measures of how uncertain a bit is

Let a and b be the weights of the two values of a bit. Their sum need not be 1, so that we can add up the measures over
all that an observer may see. The bit is close to uniform if its `bias` is small, and close to determined if its
`overlap` is small. Its `entropy` is tied to both. -/

noncomputable section
namespace Mod2Mod3.Weights
open Real

variable {a b : ℝ}

/-! ## The measures -/

/-- How much likelier one value is than the other. -/
def bias (a b : ℝ) : ℝ := |a - b|

/-- The Bhattacharyya parameter. -/
def overlap (a b : ℝ) : ℝ := 2 * √(a * b)

/-- The entropy in bits, multiplied by the total weight. -/
def entropy (a b : ℝ) : ℝ := (negMulLog a + negMulLog b - negMulLog (a + b)) / log 2

theorem entropy_one_sub (p : ℝ) : entropy (1 - p) p = binaryEntropy p := by
  simp [entropy, binaryEntropy_eq_binEntropy_div, binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]

theorem bias_nonneg (a b : ℝ) : 0 ≤ bias a b := abs_nonneg _

theorem overlap_nonneg (a b : ℝ) : 0 ≤ overlap a b := mul_nonneg two_pos.le (sqrt_nonneg _)

theorem bias_le (ha : 0 ≤ a) (hb : 0 ≤ b) : bias a b ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩

/-- A measure is homogeneous if it is proportional to the total weight. -/
def Homogeneous (φ : ℝ → ℝ → ℝ) : Prop := ∀ t a b, 0 ≤ t → φ (t * a) (t * b) = t * φ a b

theorem homogeneous_bias : Homogeneous bias := fun t a b ht => by
  rw [bias, ← mul_sub, abs_mul, abs_of_nonneg ht, bias]

theorem homogeneous_overlap : Homogeneous overlap := fun t a b ht => by
  rw [overlap, mul_mul_mul_comm, sqrt_mul (mul_self_nonneg t), sqrt_mul_self ht, overlap, mul_left_comm]

theorem homogeneous_entropy : Homogeneous entropy := fun t a b _ => by
  simp only [entropy, ← mul_add, negMulLog_mul]
  ring

/-! ## How they are related -/

/-- Two weights are a total weight t times two probabilities. -/
theorem exists_probability (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ t p, 0 ≤ t ∧ 0 ≤ p ∧ p ≤ 1 ∧ a = t * (1 - p) ∧ b = t * p := by
  rcases (add_nonneg ha hb).eq_or_lt with zero | pos
  · exact ⟨0, 0, le_rfl, le_rfl, zero_le_one, by linarith, by linarith⟩
  · exact ⟨a + b, b / (a + b), pos.le, by positivity, (div_le_one pos).2 (by linarith), by field, by field⟩

theorem entropy_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ entropy a b := by
  obtain ⟨t, p, ht, lower, upper, rfl, rfl⟩ := exists_probability ha hb
  rw [homogeneous_entropy _ _ _ ht, entropy_one_sub]
  exact mul_nonneg ht (binaryEntropy_nonneg lower upper)

theorem entropy_le (ha : 0 ≤ a) (hb : 0 ≤ b) : entropy a b ≤ a + b := by
  obtain ⟨t, p, ht, lower, upper, rfl, rfl⟩ := exists_probability ha hb
  rw [homogeneous_entropy _ _ _ ht, entropy_one_sub]
  linear_combination t * binaryEntropy_le_one lower upper

/-- A bit with a small overlap has little entropy. -/
theorem entropy_le_overlap (ha : 0 ≤ a) (hb : 0 ≤ b) : entropy a b ≤ 3 * overlap a b := by
  obtain ⟨t, p, ht, lower, upper, rfl, rfl⟩ := exists_probability ha hb
  rw [homogeneous_entropy _ _ _ ht, homogeneous_overlap _ _ _ ht, entropy_one_sub, overlap, sqrt_mul' _ lower, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ht
  -- The entropy is at most three times the root of either probability, and one of the two roots is at least 1/2.
  rcases le_total p (1 / 2) with half | half
  · have root : 1 / 2 ≤ √(1 - p) := le_sqrt_of_sq_le (by linarith)
    linear_combination binaryEntropy_le_three_mul_sqrt lower upper + 6 * √p * root
  · have root : 1 / 2 ≤ √p := le_sqrt_of_sq_le (by linarith)
    rw [← binaryEntropy_one_sub]
    linear_combination binaryEntropy_le_three_mul_sqrt (sub_nonneg.2 upper) (sub_le_self 1 lower) + 6 * √(1 - p) * root

/-- A bit with a small bias has nearly full entropy. -/
theorem le_entropy_add_bias (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b ≤ entropy a b + bias a b := by
  obtain ⟨t, p, ht, lower, upper, rfl, rfl⟩ := exists_probability ha hb
  rw [homogeneous_entropy _ _ _ ht, homogeneous_bias _ _ _ ht, entropy_one_sub, bias, ← max_sub_min_eq_abs]
  linear_combination t * two_mul_min_le_binaryEntropy lower upper - t * min_add_max p (1 - p)

/-- The weight of the less likely value is at most the overlap. -/
theorem min_le_overlap (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ overlap a b := calc
  min a b ≤ √(a * b) := le_sqrt_of_sq_le ((sq _).trans_le (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha))
  _ ≤ overlap a b := le_mul_of_one_le_left (sqrt_nonneg _) one_le_two

/-- In terms of the square roots of the weights, the overlap is a polynomial. -/
theorem exists_roots (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ p q, 0 ≤ p ∧ 0 ≤ q ∧ overlap a b = 2 * (p * q) ∧ a = p ^ 2 ∧ b = q ^ 2 :=
  ⟨√a, √b, sqrt_nonneg a, sqrt_nonneg b, by rw [overlap, sqrt_mul ha], (sq_sqrt ha).symm, (sq_sqrt hb).symm⟩

/-- The overlap and the bias are not both close to the total weight. -/
theorem overlap_add_bias_le (ha : 0 ≤ a) (hb : 0 ≤ b) : overlap a b + bias a b ≤ 3 / 2 * (a + b) := by
  obtain ⟨p, q, -, -, product, rfl, rfl⟩ := exists_roots ha hb
  rw [product, bias]
  rcases abs_choice (p ^ 2 - q ^ 2) with sign | sign <;> rw [sign]
  · linarith [sq_nonneg (p - 2 * q), sq_nonneg q]
  · linarith [sq_nonneg (q - 2 * p), sq_nonneg p]

end Mod2Mod3.Weights
