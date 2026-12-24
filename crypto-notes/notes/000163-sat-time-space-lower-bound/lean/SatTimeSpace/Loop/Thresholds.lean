import SatTimeSpace.Constants
/-!
# When the loop makes progress

A segment of r steps is verified in time r^θ. For each of the three values of θ, this file finds the
c for which condition (3.2) holds all the way to the goal. These are the dots in Figure 3.
-/
namespace SatTimeSpace.Loop

/-- Condition (3.2), with ν = c - γ, holds from γ = 1 up to the goal γ = c - 1/c. -/
def Progress (c : ℝ) (θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ γ, 1 ≤ γ → γ ≤ c - 1 / c → (c - 1) * γ + θ (c - γ) γ * (γ - 1) < γ

variable {c : ℝ} {θ : ℝ → ℝ → ℝ}

theorem one_le_goal (hc : 1.8 ≤ c) : 1 ≤ c - 1 / c := by
  have : 1 / c ≤ 0.8 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- At c = 2 the loop cannot even start. -/
theorem Progress.lt_two (progress : Progress c θ) : c < 2 :=
  not_le.1 fun large => by linarith [progress 1 le_rfl (one_le_goal (by linarith))]

/-- Step by step, the condition is γ < 1/(c - 1). It fails first at the goal. -/
theorem progress_step_by_step (hc : 1 < c) : Progress c (fun _ _ => 1) ↔ c < c₀ := by
  have c_pos : 0 < c := by linarith
  have at_goal : (c - 1) * (c - 1 / c) - 1 = (c ^ 3 - c ^ 2 - 2 * c + 1) / c := by field_simp; ring
  have sign : (c - 1) * (c - 1 / c) - 1 < 0 ↔ c < c₀ := by
    rw [at_goal, div_lt_iff₀ c_pos, zero_mul]; exact threshold_c₀.neg_iff hc.le
  refine ⟨fun progress => not_le.1 fun above => ?_, fun below γ _ hγ => ?_⟩
  · have := progress _ (one_le_goal (by linarith [value_c₀.1])) le_rfl
    exact absurd (sign.1 (by linarith)) (not_lt.2 above)
  · linarith [sign.2 below, mul_le_mul_of_nonneg_left hγ (sub_nonneg.2 hc.le)]

/-- With the speedup, it is γ² - (2c - 1) γ + c > 0. This too fails first at the goal. -/
theorem progress_with_speedup (hc : 1 < c) : Progress c (fun ν _ => ν) ↔ c < cHidden := by
  have c_pos : 0 < c := by linarith
  have at_goal : (2 * c - 1) * (c - 1 / c) - (c - 1 / c) ^ 2 - c =
      (c ^ 4 - 2 * c ^ 3 + c - 1) / c ^ 2 := by field_simp; ring
  have sign : (2 * c - 1) * (c - 1 / c) - (c - 1 / c) ^ 2 - c < 0 ↔ c < cHidden := by
    rw [at_goal, div_lt_iff₀ (by positivity), zero_mul]; exact threshold_cHidden.neg_iff hc.le
  refine ⟨fun progress => not_le.1 fun above => ?_, fun below γ _ hγ => ?_⟩
  · have := progress _ (one_le_goal (by linarith [value_cHidden.1])) le_rfl
    exact absurd (sign.1 (by linarith)) (not_lt.2 above)
  · have : 1 / 2 ≤ 1 / c := one_div_le_one_div_of_le c_pos (by linarith [value_cHidden.2])
    have decreasing : 0 ≤ (c - 1 / c - γ) * (c - 1 + 1 / c - γ) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [sign.2 below]

/-- In batches, it is γ² - (c² - 1) γ + c (c - 1) > 0. This fails as soon as the quadratic has a real
root, and its discriminant is (c - 1)(c³ + c² - 5c - 1). -/
theorem progress_with_batches (hc : 1 < c) :
    Progress c (fun ν γ => (c - 1) * ν / γ) ↔ c < c₁ := by
  have d_pos : 0 < c - 1 := by linarith
  have condition : ∀ γ, 1 ≤ γ → ((c - 1) * γ + (c - 1) * (c - γ) / γ * (γ - 1) < γ ↔
      (c - 1) * (c ^ 3 + c ^ 2 - 5 * c - 1) < (2 * γ - (c ^ 2 - 1)) ^ 2) := fun γ hγ => by
    have γ_pos : 0 < γ := by linarith
    rw [← lt_sub_iff_add_lt', div_mul_eq_mul_div, div_lt_iff₀ γ_pos]
    constructor <;> intro h <;> linarith
  have sign : c ^ 3 + c ^ 2 - 5 * c - 1 < 0 ↔ c < c₁ := threshold_c₁.neg_iff hc.le
  refine ⟨fun progress => not_le.1 fun above => ?_, fun below γ hγ _ => ?_⟩
  · -- The minimum of the quadratic lies before the goal.
    have low : 1 ≤ (c ^ 2 - 1) / 2 := by nlinarith [value_c₁.1]
    have high : (c ^ 2 - 1) / 2 ≤ c - 1 / c := by
      rw [show c - 1 / c = (c ^ 2 - 1) / c by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) progress.lt_two.le
    have := (condition _ low).1 (progress _ low high)
    linarith [mul_nonneg d_pos.le (not_lt.1 (mt sign.1 (not_lt.2 above)))]
  · exact (condition γ hγ).2 ((mul_neg_of_pos_of_neg d_pos (sign.2 below)).trans_le (sq_nonneg _))

end SatTimeSpace.Loop
