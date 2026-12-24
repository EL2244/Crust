import ConstantNoise.Background.Powers
import ConstantNoise.Failure.Channel
import ConstantNoise.Failure.ListLength
import ConstantNoise.Failure.Numbers
import ConstantNoise.Failure.SixBlocks

/-!
# The failure probability

The decoder sees six blocks, each with an error pattern and an inner code (`Channel`). The two are dealt with
separately.

* The score of the true symbol depends only on the errors. Their bits are not independent, but their rows are, once the
  noise E' that was added to A S is fixed (`TypicalNoise`, `Krawtchouk`, `Biases`, `RowTransform`, `Inversion`, `Scores`).
* The scores of the wrong symbols depend on the inner code, and few of them are high (`Rivals`, `Ranks`).

If the message is not a candidate, then the classes of the blocks that are not leading show one of a list of profiles
(`Candidates`, `Profiles`). The probability of this is a sum over sorted levels (`SortedBlocks`, `SixBlocks`), which the kernel
evaluates in integers, always rounding up (`Tables`, `Numbers`).

Our estimates for the true score are simpler than the paper's, and somewhat weaker. We make up for this by noting that
the decoder may ignore either of the two worst blocks, so that both must be bad.

That the decoder's list is short is proved in `ListLength`, from `OuterCode`, `Choices` and `ChoiceCount`.
-/

noncomputable section
namespace ConstantNoise
open Failure

/-- On typical noise, no true score is so high that its level wraps around. -/
theorem Failure.pr_wraps : (sixBlocks.pr fun p => Typical p.1 ∧ ∃ g, 13654 ≤ signSum (p.2 g).1) ≤ 6 / 2 ^ 130 := by
  rw [sixBlocks, Law.pr_bind]
  refine Law.ex_le_const _ fun E => ?_
  rw [Law.pr_map]
  by_cases typical : Typical E
  · refine (Law.pr_mono _ fun _ => And.right).trans
      ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ 130) fun g => ?_).trans (by norm_num))
    rw [Law.pr_pi_apply (fun _ => blockLaw (syndromeNoise E)) g fun b => 13654 ≤ signSum b.1]
    exact (congrArg (Law.pr · fun e => 13654 ≤ signSum e) (Law.prod_map_fst _ _)).le.trans typical.mild.pr_wraps
  · rw [Law.pr_eq_zero _ fun _ h => typical h.1]; positivity

theorem Failure.pr_atypical : (sixBlocks.pr fun p => ¬ Typical p.1) ≤ 1 / 2 ^ 125 := by
  rw [sixBlocks, Law.pr_bind]
  exact (Law.ex_congr _ fun E => Law.ex_const _ _).le.trans pr_not_typical

/-- The main term: three, four, five or all six blocks are lost. -/
theorem Failure.pr_lost :
    (sixBlocks.pr fun p => ∃ extra ∈ Finset.range 4, Typical p.1 ∧ (certificate extra).SomeLost extra p.2) ≤ 4.8 / 2 ^ 120 := by
  refine (Law.pr_exists_mem_le _ _ _).trans (le_trans ?_ sum_of_bounds)
  exact Finset.sum_le_sum fun extra h => (certificate extra).pr_someLost (Nat.le_of_lt_succ (Finset.mem_range.1 h))

/-- There are three ways for the message to miss the list. -/
theorem Failure.Defeats.causes {x : Fin 6 → Block} (defeats : Defeats x) (E : SharedNoise) :
    ¬ Typical E ∨ (Typical E ∧ ∃ g, 13654 ≤ signSum (x g).1) ∨
      ∃ extra ∈ Finset.range 4, Typical E ∧ (certificate extra).SomeLost extra x := by
  refine imp_iff_not_or.1 fun typical => or_iff_not_imp_left.2 fun noWrap => ?_
  obtain ⟨extra, le, someLost⟩ := defeats.someLost fun g => not_le.1 fun h => noWrap ⟨typical, g, h⟩
  exact ⟨extra, Finset.mem_range.2 (by omega), typical, someLost _ (certificate_complete extra le)⟩

/-- With exact noise, the message is a candidate except with probability 4.85 · 2^-120. -/
theorem Failure.pr_defeats : (sixBlocks.pr fun p => Defeats p.2) ≤ 4.85 / 2 ^ 120 :=
  calc _ ≤ _ := sixBlocks.pr_le_add fun p (defeats : Defeats p.2) => defeats.causes p.1
    _ ≤ 1 / 2 ^ 125 + (6 / 2 ^ 130 + 4.8 / 2 ^ 120) :=
      add_le_add pr_atypical ((Law.pr_or_le _ _ _).trans (add_le_add pr_wraps pr_lost))
    _ ≤ 4.85 / 2 ^ 120 := by norm_num

theorem Failure.rpow_ge : (4.9 : ℝ) / 2 ^ 120 ≤ 2 ^ (-117.7 : ℝ) := by
  rw [show (-117.7 : ℝ) = 2.3 - (120 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (le_two_rpow 23) (by positivity)

/-- The bound on the mean of f(x), with a little to spare. -/
theorem mean_failure_le (compression : CompressionCoupling) : uniformSets.ex worstFailure ≤ 2 ^ (-117.7 : ℝ) - 1 / 2 ^ 200 := by
  have inexact : (2 : ℝ) ^ (-131.4 : ℝ) ≤ (2 ^ 131)⁻¹ := by
    rw [← Real.rpow_natCast 2 131, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc _ ≤ _ := worstFailure_le compression
    _ ≤ (2 ^ 131)⁻¹ + 4.85 / 2 ^ 120 := add_le_add inexact pr_defeats
    _ ≤ 4.9 / 2 ^ 120 - 1 / 2 ^ 200 := by norm_num
    _ ≤ _ := sub_le_sub_right rpow_ge _

/-- **Failure probability** -/
theorem failures_are_rare_of (compression : CompressionCoupling) : FailuresAreRare :=
  (mean_failure_le compression).trans_lt (sub_lt_self _ (by positivity))

/-- **The faint channel** -/
theorem faint_channel : FaintChannel := fun A x S ℓ m j r weight => by
  have bias := bias_addSecretRows x j r
  rw [Law.ex_bitSign, weight, Parameters.w_eq] at bias
  simp only [addSecretRows_eq]
  simp only [back, codeword, Fin.append_right, (by decide : ∀ e c : F2, e + c = c ↔ ¬ e = 1), Law.pr_not]
  linarith

end ConstantNoise
