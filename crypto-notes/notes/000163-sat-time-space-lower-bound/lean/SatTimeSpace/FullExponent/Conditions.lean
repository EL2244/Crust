import SatTimeSpace.Constants
/-!
# The two conditions of Figure 4

This is the algebra in Steps 2 and 3 of the proof of the main theorem. Write d = c - 1 and
χ = c² d³ - c d - 1, which is negative for c < c*. If γ ≤ 1/d², then Proposition 8.5 improves γ, and if
γ ≥ 1/d², then Proposition 10.3 improves β.
-/
namespace SatTimeSpace.Conditions

variable {c β γ η : ℝ}

/-- The quadratic p(ξ) = ξ² - d (c + 1) ξ + d c decreases up to 1/d², and
d⁴ p(1/d²) = (d - 1) χ > 0. -/
theorem p_pos (large : 1.9 ≤ c) (below : c < cStar) (small : (c - 1) ^ 2 * γ ≤ 1) :
    0 < γ ^ 2 - (c - 1) * (c + 1) * γ + (c - 1) * c := by
  have χ_neg : c ^ 2 * (c - 1) ^ 3 - c * (c - 1) - 1 < 0 :=
    (threshold_cStar.neg_iff (by linarith)).2 below
  have at_end := mul_pos_of_neg_of_neg (by linarith [value_cStar.2] : c - 2 < 0) χ_neg
  have slope : (0.9 : ℝ) ^ 3 * 2.9 ≤ (c - 1) ^ 3 * (c + 1) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 3) (by linarith) (by norm_num)
      (pow_nonneg (by linarith) 3)
  have decreasing : 0 ≤ (1 - (c - 1) ^ 2 * γ) * ((c - 1) ^ 3 * (c + 1) - 1 - (c - 1) ^ 2 * γ) :=
    mul_nonneg (by linarith) (by linarith)
  exact pos_of_mul_pos_right (a := (c - 1) ^ 4) (by linarith) (by positivity)

/-- The quadratic p₁(ξ) = ξ² + (1 - d) ξ - c d² increases, and d⁴ p₁(1/d²) = -(d² - d + 1) χ > 0. -/
theorem p₁_pos (large : 1.9 ≤ c) (below : c < cStar) (big : 1 ≤ (c - 1) ^ 2 * γ) :
    0 < γ ^ 2 + (2 - c) * γ - c * (c - 1) ^ 2 := by
  have χ_neg : c ^ 2 * (c - 1) ^ 3 - c * (c - 1) - 1 < 0 :=
    (threshold_cStar.neg_iff (by linarith)).2 below
  have small : 0 < 2 - c := by linarith [value_cStar.2]
  have at_start := mul_neg_of_pos_of_neg (by positivity : 0 < (c - 1) ^ 2 + (2 - c)) χ_neg
  have increasing : 0 ≤ ((c - 1) ^ 2 * γ - 1) * ((c - 1) ^ 2 * γ + 1 + (2 - c) * (c - 1) ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (by linarith) (by positivity))
  exact pos_of_mul_pos_right (a := (c - 1) ^ 4) (by linarith) (by positivity)

/-- **Step 2.** For γ ≤ 1/d², the second condition of Proposition 8.5 holds strictly at η = γ. -/
theorem can_raise (large : 1.9 ≤ c) (below : c < cStar) (hγ : 1 ≤ γ) (step_one : (1 + β) * γ ≤ c)
    (small : (c - 1) ^ 2 * γ ≤ 1) : (c - 1) * γ + (c - 1) * β * (γ - 1) < γ := by
  have worst_β := mul_le_mul_of_nonneg_left step_one
    (mul_nonneg (by linarith : 0 ≤ c - 1) (by linarith : 0 ≤ γ - 1))
  exact lt_of_mul_lt_mul_right (by linarith [p_pos large below small]) (by linarith : 0 ≤ γ)

/-- **Step 3.** For γ ≥ 1/d², conditions (10.1) and (10.2) hold strictly at
η* = c² / ((1 + β) γ). -/
theorem can_descend (large : 1.9 ≤ c) (below : c < cStar) (hβ : 0 ≤ β) (hγ : 1 ≤ γ) (hη : 0 < η)
    (step_one : (1 + β) * γ ≤ c) (big : 1 ≤ (c - 1) ^ 2 * γ) (star : η * ((1 + β) * γ) = c ^ 2) :
    (c - 1) * η + (c - 1) * β * (η - 1) < (1 + γ) * η / c ∧ β * (η - 1) < (c - 1) * η - η / c := by
  have c_pos : 0 < c := by linarith
  have γ_pos : 0 < γ := by linarith
  have c_le : c ≤ 1.9088 := by linarith [value_cStar.2]
  constructor
  · -- The condition is hardest to meet for (1 + β) γ = c, where it says that p₁(γ) > 0.
    have worst_β : 0 ≤ (c - 1) * (c - (1 + β) * γ) * (c ^ 2 - c - (1 + β) * γ + γ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg (c - 1)])
    have at_worst := mul_pos c_pos (p₁_pos large below big)
    obtain rfl : η = c ^ 2 / ((1 + β) * γ) := eq_div_of_mul_eq (by positivity) star
    refine sub_pos.1 ((div_pos (add_pos_of_pos_of_nonneg at_worst worst_β)
      (by positivity : 0 < (1 + β) * γ ^ 2)).trans_eq ?_)
    field_simp
    ring
  · have γ_ge : 1.21 ≤ γ := by
      linarith [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (by linarith : c - 1 ≤ 0.9088) 2) γ_pos.le]
    have η_le : (1 + β) * η ≤ 3.02 := by
      linarith [mul_le_mul_of_nonneg_left γ_ge (by positivity : 0 ≤ (1 + β) * η),
        pow_le_pow_left₀ c_pos.le c_le 2]
    have left : β * (η - 1) ≤ 0.36 * η := by
      linarith [mul_le_mul_of_nonneg_left η_le hβ, mul_nonneg hη.le (sq_nonneg (β - 67 / 66))]
    have scaled := mul_le_mul_of_nonneg_right large hη.le
    have right : η / c ≤ 0.53 * η := (div_le_iff₀ c_pos).2 (by linarith)
    linarith

end SatTimeSpace.Conditions
