import DegreeFalls.Thresholds.Above
import DegreeFalls.Thresholds.Below

/-!
# The thresholds (Section 7)

Below a threshold, the examples from a curve and the transfer make almost every system regular. Above it, the series has
a negative coefficient, so no system is regular.

The square roots come from the best choice of the curve's degrees (`Thresholds/Budgets.lean`). The transfer is used
twice: first to merge the examples for all bidegrees into one quadratic example (`Thresholds/Examples.lean`), and then
on that example.
-/

namespace DegreeFalls

/-- It is enough to treat `M / x` and `y / M` larger than any given constants. -/
theorem exists_constant {ε : ℝ} (pos : 0 < ε) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y M : ℝ, 0 ≤ x → C * x ≤ M → M ≤ y / C → x ≤ M ∧ A * x ≤ ε ^ 2 * M ∧ B * M ≤ y := by
  obtain ⟨C, one, hA, hB⟩ : ∃ C : ℝ, 1 ≤ C ∧ A / ε ^ 2 ≤ C ∧ B ≤ C := ⟨max 1 (max (A / ε ^ 2) B), by simp⟩
  refine ⟨C, by linarith, fun x y M hx many few => ?_⟩
  rw [div_le_iff₀ (by positivity)] at hA
  rw [le_div_iff₀ (by linarith)] at few
  have more : x ≤ M := (le_mul_of_one_le_left hx one).trans many
  exact ⟨more, by linarith [mul_le_mul_of_nonneg_right hA hx, mul_le_mul_of_nonneg_left many (sq_nonneg ε)],
    by linarith [mul_le_mul_of_nonneg_right hB (hx.trans more)]⟩

/-- **Theorem 1.2.** -/
theorem bilinear_threshold : BilinearThreshold := by
  intro ε pos lt
  obtain ⟨B, above⟩ := Bilinears.not_regular_above pos lt
  obtain ⟨C, C_pos, range⟩ := exists_constant pos 23040 (max 1 B)
  refine ⟨C, C_pos, fun m n M hM many few => ?_⟩
  obtain ⟨more, many, few⟩ := range _ _ _ (by positivity) many few
  obtain ⟨one, few⟩ := max_le_iff.1 ((le_div_iff₀ (Nat.cast_pos.2 hM)).2 few)
  have hm : m ≠ 0 := by rintro rfl; norm_num at one
  exact ⟨Bilinears.pr_not_regular_below pos lt (by omega) many, above m n M (by exact_mod_cast more) few⟩

/-- **Theorem 1.1.** -/
theorem quadratic_threshold : QuadraticThreshold := by
  intro ε pos lt
  obtain ⟨B, above⟩ := exists_predicted_neg pos
  obtain ⟨C, C_pos, range⟩ := exists_constant pos 368640 B
  refine ⟨C, C_pos, fun n M hn many few => ?_⟩
  obtain ⟨more, many, few⟩ := range _ _ _ n.cast_nonneg many few
  obtain ⟨d, le, negative⟩ := above n M hn (by have := Nat.cast_le.1 more; omega) few
  exact ⟨Quadratics.pr_not_regular_below pos lt hn many,
    fun f D high reg => (reg.predicted_nonneg (Nat.cast_le.1 (le.trans high))).not_gt negative⟩

/-- The series turns negative at the threshold, and not before, since regular systems exist until then. -/
theorem predicted_degree : PredictedDegree := by
  intro ε pos lt
  obtain ⟨B, above⟩ := exists_predicted_neg pos
  obtain ⟨C, C_pos, range⟩ := exists_constant pos 92160 (max B (16 / ε))
  refine ⟨C, C_pos, fun n M hn many few => ?_⟩
  obtain ⟨more, many, few⟩ := range _ _ _ n.cast_nonneg many few
  have more : n ≤ M := Nat.cast_le.1 more
  have hM : 0 < M := hn.trans_le more
  have few {B'} (le : B' ≤ max B (16 / ε)) := (mul_le_mul_of_nonneg_right le M.cast_nonneg).trans few
  refine ⟨fun d low => ?_, above n M hn (by omega) (few (le_max_left _ _))⟩
  have room := few (le_max_right _ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ pos] at room
  rw [le_div_iff₀ (by positivity)] at low
  obtain ⟨f, reg⟩ := hasQuadraticExample_of_below (M := M) (D := d + 1) (half_pos pos) (by linarith) hn (by linarith)
    (by push_cast; linarith)
  exact predicted_pos hM (by omega) fun _ => reg.predicted_nonneg

/-- In total degree, the threshold for bilinear forms is `mn / (2M)`. That line touches the curve where `a = b`. -/
theorem bilinear_total_threshold {ε : ℝ} (pos : 0 < ε) (lt : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n M : ℕ, 0 < M → C * (m + n) ≤ M → M ≤ (m * n : ℝ) / C → m + n ≤ M ∧
      (unif (Bilinears M m n)).pr (fun f => ¬ ∀ a b, a + b = ⌊(1 - ε) * (m * n / (2 * M))⌋₊ → f.RegularUpTo a b)
        ≤ (2 : ℝ) ^ (-(ε * M / 4)) := by
  obtain ⟨C, C_pos, range⟩ := exists_constant pos 23040 1
  refine ⟨C, C_pos, fun m n M hM many few => ?_⟩
  obtain ⟨more, many, few⟩ := range _ _ _ (by positivity) many few
  have hm : m ≠ 0 := by rintro rfl; simp [hM.ne'] at few
  refine ⟨by exact_mod_cast more, (Law.pr_mono _ ?_).trans (Bilinears.pr_not_regular_below pos lt (by omega) many)⟩
  simp only [not_forall]
  refine fun f ⟨a, b, total, bad⟩ => ⟨a, b, ?_, bad⟩
  have := sub_pos.2 lt
  calc (√a + √b) ^ 2 ≤ 2 * ((a + b : ℕ) : ℝ) := sq_sqrt_add_sqrt_le a b
    _ ≤ 2 * ((1 - ε) * (m * n / (2 * M))) := by rw [total]; gcongr; exact Nat.floor_le (by positivity)
    _ = (1 - ε) * (m * n / M) := by field_simp

end DegreeFalls
