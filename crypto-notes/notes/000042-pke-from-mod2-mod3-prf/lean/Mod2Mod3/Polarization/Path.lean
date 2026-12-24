import Mod2Mod3.Polarization.Step

/-! # A sequence of steps that pulls two sources apart

Apply the same steps to two sources. On average the gap between their entropies stays as it is and their potentials
shrink, so we can choose the steps one by one such that both happen at once. In the end each source is nearly uniform or
nearly determined. Since the first still has more entropy, it is the uniform one, and the second is the determined one. -/

noncomputable section
namespace Mod2Mod3

/-- `S path` is the source that the steps in `path` make from `S []`. The last step is listed first. -/
def IsTree (S : List Step → Source) : Prop := ∀ s path, Source.IsStep s (S path) (S (s :: path))

variable {S S' : List Step → Source}

/-- The gap in entropy, with a penalty for the potentials. -/
def score (S S' : Source) (penalty : ℝ) : ℝ := S.entropy - S'.entropy - penalty * (S.potential + S'.potential)

/-- Each step lets us raise the penalty by a factor 100/99 without lowering the score. -/
theorem exists_path_score (tree : IsTree S) (tree' : IsTree S') (l : ℕ) {penalty : ℝ} (nonneg : 0 ≤ penalty) :
    ∃ path : List Step, path.length = l ∧
      score (S []) (S' []) ((99 / 100) ^ l * penalty) ≤ score (S path) (S' path) penalty := by
  induction l generalizing penalty with
  | zero => exact ⟨[], rfl, by rw [pow_zero, one_mul]⟩
  | succ l ih =>
    obtain ⟨path, rfl, sofar⟩ := ih (penalty := 99 / 100 * penalty) (by linarith)
    have average : 2 * score (S path) (S' path) (99 / 100 * penalty) ≤
        score (S (.minus :: path)) (S' (.minus :: path)) penalty + score (S (.plus :: path)) (S' (.plus :: path)) penalty := by
      have preserved := Source.entropy_preserved (tree .minus path) (tree .plus path)
      have preserved' := Source.entropy_preserved (tree' .minus path) (tree' .plus path)
      have shrinks := mul_le_mul_of_nonneg_left (Source.potential_shrinks (tree .minus path) (tree .plus path)) nonneg
      have shrinks' := mul_le_mul_of_nonneg_left (Source.potential_shrinks (tree' .minus path) (tree' .plus path)) nonneg
      unfold score
      linarith
    rw [pow_succ, mul_assoc]
    rcases le_total (score (S (.minus :: path)) (S' (.minus :: path)) penalty)
      (score (S (.plus :: path)) (S' (.plus :: path)) penalty) with better | better
    · exact ⟨.plus :: path, rfl, by linarith⟩
    · exact ⟨.minus :: path, rfl, by linarith⟩

/-- If the score is positive in spite of a high penalty, then the first source is nearly uniform and the second is nearly
determined. -/
theorem polarized_of_score {S S' : Source} {η : ℝ} (pos : 0 < η) (small : η ≤ 1 / 3) (good : 0 < score S S' η⁻¹) :
    S.bias ≤ η ∧ S'.overlap ≤ η := by
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = S.entropy - S'.entropy := ⟨_, rfl⟩
  have potentials : S.potential + S'.potential < η * gap := (inv_mul_lt_iff₀ pos).1 (hgap ▸ sub_pos.1 good)
  have nonneg := S.potential_nonneg
  have nonneg' := S'.potential_nonneg
  have gap_pos : 0 < gap := (mul_pos_iff_of_pos_left pos).1 (by linarith)
  have gap_le : gap ≤ 1 := by linarith [S.entropy_le_one, S'.entropy_nonneg]
  -- In each source the gap keeps one factor of the potential large, so the other factor is small.
  have other {x y Φ : ℝ} (hy : 0 ≤ y) (large : gap / 3 ≤ x) (product : Φ ^ 2 = x * y) (hΦ : 0 ≤ Φ) (le : Φ ≤ η * gap) :
      y ≤ η := by
    have third : η * gap ≤ 1 / 3 := (mul_le_mul small gap_le gap_pos.le (by norm_num)).trans_eq (mul_one _)
    have square := mul_le_mul le (le.trans third) hΦ (hΦ.trans le)
    refine le_of_mul_le_mul_left ?_ (div_pos gap_pos three_pos)
    linarith [mul_le_mul_of_nonneg_right large hy]
  exact ⟨other S.bias_nonneg (by linarith [S.entropy_le_overlap, S'.entropy_nonneg]) S.potential_sq nonneg (by linarith),
    other S'.overlap_nonneg (by linarith [S.entropy_le_one, S'.le_entropy_add_bias]) (S'.potential_sq.trans (mul_comm ..))
      nonneg' (by linarith)⟩

/-- **Polarization.** A gap η in entropy becomes all or nothing after O(log 1/η) steps. -/
theorem exists_polarizing_path (tree : IsTree S) (tree' : IsTree S') {η : ℝ} {l : ℕ} (pos : 0 < η) (small : η ≤ 1 / 3)
    (gap : η ≤ (S []).entropy - (S' []).entropy) (long : 2 * (99 / 100) ^ l < η ^ 2) :
    ∃ path : List Step, path.length = l ∧ (S path).bias ≤ η ∧ (S' path).overlap ≤ η := by
  obtain ⟨path, length, better⟩ := exists_path_score tree tree' l (inv_pos.2 pos).le
  refine ⟨path, length, polarized_of_score pos small (lt_of_lt_of_le ?_ better)⟩
  have low : (99 / 100 : ℝ) ^ l * η⁻¹ < η / 2 := (mul_inv_lt_iff₀ pos).2 (by linarith)
  have penalty := mul_le_mul_of_nonneg_left (add_le_add (S []).potential_le_one (S' []).potential_le_one)
    (show 0 ≤ (99 / 100 : ℝ) ^ l * η⁻¹ by positivity)
  unfold score
  linarith

end Mod2Mod3
