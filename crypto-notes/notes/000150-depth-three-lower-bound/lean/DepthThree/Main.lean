import DepthThree.Explicit
import DepthThree.Product

/-!
# The three theorems of the introduction
-/

noncomputable section

namespace DepthThree

open Filter Real

/-- The bounds of Theorem 1.1 hold for the paper's polynomial: Proposition 10.3, with `m = (1 - o(1)) n`. -/
theorem size_three_hardPolynomial {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (2 : ℝ) ^ ((1 - ε) * √(n * logb 2 n) / 500) ≤ size 3 (hardPolynomial groupCount n) ∧
    size 3 (hardPolynomial groupCount n) ≤ (2 : ℝ) ^ ((1 + ε) * √(n * logb 2 n)) := by
  filter_upwards [size_hardPolynomial (D := 3) (r := groupCount) (by omega) (by growth),
    tendsto_mainPart.eventually (size_of_form ε hε), eventually_mainPart_ge (α := 1 / 2) hε]
    with n padding ⟨lower, upper⟩ most
  simp only [← sqrt_eq_rpow] at most
  have part : √(mainPart n * logb 2 (mainPart n)) ≤ √(n * logb 2 n) := by
    grw [logb_natCast_le_logb_natCast one_le_two (mainPart_le n), mainPart_le]
  rw [padding]
  constructor
  · refine le_trans ?_ (Nat.cast_le.2 lower.le)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (le_trans (by linarith) (Nat.le_ceil _))
  · exact upper.trans (rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left part (by linarith)))

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem :=
  ⟨hardPolynomial groupCount, isExplicitCubic_hardPolynomial polyTime_groupCount, fun _ => size_three_hardPolynomial⟩

/-- **Theorem 1.2.** The same polynomial, with fewer and larger groups. -/
theorem every_depth : EveryDepth := by
  intro D three
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' three
  obtain ⟨c, pos, bound⟩ := eventually_size_deep_ge d
  refine ⟨hardPolynomial (deepGroupCount d), isExplicitCubic_hardPolynomial (polyTime_deepGroupCount d),
    c / 2, 4 * d + 8, half_pos pos, ?_⟩
  filter_upwards [size_hardPolynomial (D := d + 3) (by omega) (few_coefficients d), tendsto_mainPart.eventually bound,
    tendsto_mainPart.eventually (eventually_size_deep_le d),
    eventually_mainPart_ge (α := ((d + 2 : ℕ) : ℝ)⁻¹) one_half_pos] with n padding lower upper most
  have part : mainPart n * logb 2 (mainPart n) ≤ n * logb 2 n := by
    grw [logb_natCast_le_logb_natCast one_le_two (mainPart_le n), mainPart_le]
  rw [padding, one_div, show ((d + 3 : ℕ) - 1 : ℝ) = (d + 2 : ℕ) by push_cast; ring]
  exact ⟨(rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left most pos.le])).trans lower,
    upper.trans (rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) part (by positivity)) (by positivity)))⟩

private theorem eventually_root_le : ∀ᶠ b : ℕ in atTop, √((4 * b - 1) * logb 2 (4 * b - 1)) ≤ 3 * √(b * logb 2 b) := by
  have large : ∀ᶠ b : ℕ in atTop, (4 * b - 1) * logb 2 (4 * b - 1) ≤ 9 * (b * logb 2 b) := by growth
  filter_upwards [large] with b h
  exact sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt (by positivity)]; linarith⟩

/-- **Theorem 1.3.** The product is uncorrelated with CNFs of width `c √(b log b)`, so Lemma 6.3 applies. -/
theorem product_of_three : ProductOfThree := by
  obtain ⟨c, pos, uncorrelated⟩ := tripleProduct_uncorrelated
  have large : ∀ᶠ b : ℕ in atTop, 10 ≤ c * √(b * logb 2 b) ∧ (4 * b : ℕ) + 3 ≤ (2 : ℝ) ^ (c * √(b * logb 2 b) / 2) := by
    clear uncorrelated
    growth
  refine ⟨c / 6, by positivity, ?_⟩
  filter_upwards [uncorrelated, large, eventually_root_le] with b uncorrelated ⟨ten, inputs⟩ root
  have wires := size_three_of_uncorrelated (Nat.floor_pos.2 (by linarith))
    (uncorrelated _ (Nat.floor_le (by positivity)))
  simp only [Fintype.card_sum, Fintype.card_fin] at wires
  exact (rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left root pos.le])).trans
    (two_rpow_le_of_wires (wires.trans (by omega)) ten inputs)

end DepthThree
