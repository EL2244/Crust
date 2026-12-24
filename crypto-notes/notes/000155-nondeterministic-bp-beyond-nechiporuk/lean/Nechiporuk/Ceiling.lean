import Nechiporuk.Ceiling.BooleanInputs
import Nechiporuk.Ceiling.Polynomials

/-!
# The ceiling of the method (Section 10)

The method adds up the bound (5.3) over disjoint blocks. What one block contributes is at most linear in its number of
variables, so the choice of blocks cannot help.
-/

noncomputable section

namespace Nechiporuk

open Finset Real

theorem the_method : TheMethod := by
  intro K ι _ _ _ l Y r blocks hr
  have add_up {β : Fin l → ℝ} {h : Fin l → ℕ} {size : ℕ} (total : ∑ i, h i ≤ size)
      (each : ∀ i, edgesNeeded (β i) (r i) ≤ h i) : 0.27 * ∑ i, β i / √(r i) - l ≤ size :=
    calc _ = ∑ i, edgesNeeded (β i) (r i) := by simp [edgesNeeded, mul_sum, mul_div_assoc]
      _ ≤ ∑ i, (h i : ℝ) := sum_le_sum fun i _ => each i
      _ ≤ size := by exact_mod_cast total
  refine ⟨fun P => ?_, fun G hG => ?_, fun P => ?_⟩
  · exact add_up (P.sum_reads_le Y blocks.eq_of_mem) fun i => edgesNeeded_le (Nat.cast_nonneg _) (rank_bound K ι P _ _)
  · refine add_up (G.sum_reads_le Y blocks.eq_of_mem) fun i => edgesNeeded_le (Nat.cast_nonneg _) fun hr => ?_
    obtain ⟨N, few, cover⟩ := cover_bound ι G (Y i) (r i) hG hr
    exact (Nat.cast_le.2 (Nat.sInf_le cover)).trans few
  · refine add_up ((P.sum_occurrencesIn_le Y fun i => ?_).trans_eq (one_mul _)) fun i =>
      sub_le_iff_le_add.2 (dimension_bound K ι P (Y i) (r i) (hr i)).2
    exact card_le_one.2 fun a ha a' ha' => blocks.eq_of_mem a a' i (by simpa using ha) (by simpa using ha')

/-- **Proposition 10.1.** -/
theorem ceiling_for_boolean_inputs : CeilingForBooleanInputs := by
  refine ⟨8, fun K ι _ _ _ P l Y r two blocks hr => ?_⟩
  have limits (i : Fin l) := limits_rank P (blocks.one_le_ncard i) (hr i)
  exact ⟨sum_le_improvedRate two blocks hr limits, sum_le_nechiporuk blocks hr limits⟩

theorem ceiling_for_covers : CeilingForCovers := by
  refine ⟨8, fun ι _ f l Y r two blocks hr => ?_⟩
  have limits (i : Fin l) := limits_cover f (blocks.one_le_ncard i) (hr i)
  exact ⟨sum_le_improvedRate two blocks hr limits, sum_le_nechiporuk blocks hr limits⟩

/-- **Proposition 10.3.** -/
theorem ceiling_for_polynomials : CeilingForPolynomials := by
  refine ⟨12, fun K _ l r hr => ⟨fun ι _ f Y multilinear blocks => ?_, fun k Y blocks => ?_⟩⟩
  · refine (blocks.sum_le (by positivity) fun i => multilinear_block_le multilinear (blocks.1 i) (hr i)).trans ?_
    rw [rpow_three_halves (Nat.cast_nonneg _)]
    linarith [mul_nonneg (Fintype.card ι).cast_nonneg (sqrt_nonneg (Fintype.card ι))]
  · refine (blocks.sum_le (by positivity) fun i => determinant_block_le (K := K) (blocks.1 i) (hr i)).trans_eq ?_
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, rpow_one_add' k.cast_nonneg (by norm_num), rpow_three_halves k.cast_nonneg]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring

/-- What one block contributes is at most linear in its number of variables, and in √(log c). This is why a random block does
no better than disjoint ones. -/
theorem one_block_is_linear {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {Y : Set ι} (hY : Y.Nonempty) {r : ℕ}
    (hr : 1 ≤ r) :
    let n : ℝ := Fintype.card ι
    (∀ P : (ι → Bool) → K, let β := logb 2 (productMatrix P Y r).rank / √r
      (2 ≤ n → β ≤ Y.ncard * (8 * √n / √(logb 2 n))) ∧
        β ≤ n ^ (1 / 4 : ℝ) / 2 * (Y.ncard + √(logb 2 (subfunctionCount P Y)))) ∧
    (∀ f : BooleanFunction ι, let β := logb 2 (coverNumber f Y r) / √r
      (2 ≤ n → β ≤ Y.ncard * (8 * √n / √(logb 2 n))) ∧
        β ≤ n ^ (1 / 4 : ℝ) / 2 * (Y.ncard + √(logb 2 (subfunctionCount f Y)))) ∧
    ∀ f : MvPolynomial ι K, f.IsMultilinear → logb 2 (Module.finrank K (productSpace f Y r)) / √r ≤ Y.ncard * (5 * √n) := by
  have one : (1 : ℝ) ≤ Y.ncard := Nat.one_le_cast.2 ((Set.ncard_pos (Set.toFinite _)).2 hY)
  exact ⟨fun P => ⟨((limits_rank P one hr).le_improved · hr), (limits_rank P one hr).le_nechiporuk hr⟩,
    fun f => ⟨((limits_cover f one hr).le_improved · hr), (limits_cover f one hr).le_nechiporuk hr⟩,
    fun f hf => multilinear_block_le hf hY hr⟩

/-- The same for the determinant. -/
theorem one_block_is_linear_det (K : Type) [Field K] {k r : ℕ} {Y : Set (Fin k × Fin k)} (hY : Y.Nonempty) (hr : 1 ≤ r) :
    logb 2 (Module.finrank K (productSpace (genericMatrix K k).det Y r)) / √r ≤ Y.ncard * (12 * √k) :=
  determinant_block_le hY hr

end Nechiporuk
