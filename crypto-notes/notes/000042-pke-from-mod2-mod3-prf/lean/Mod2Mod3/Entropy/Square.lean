import Mod2Mod3.Entropy.Gap
import Mod2Mod3.Statements
import Shared.LinearAlgebra.Numerical

/-! # The numbers for a square

Table 1 of the paper, by going through all 81 ways to put values at the corners. The proof of the main theorem does not depend
on this file, since it needs larger cubes. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Finset

variable {Ω Corner : Type} [Fintype Corner]

/-- A row of the table: for i = 0, …, 4, the number of cases in which our bit would be 1 at exactly i corners. -/
def tally (cases : Finset Ω) (isOne : Ω → Corner → Prop) [DecidableRel isOne] (i : Fin 5) : ℕ :=
  #{ω ∈ cases | #{u | isOne ω u} = i}

/-- The last column of the table: the key holder's average uncertainty. -/
def rowAverage (row : Fin 5 → ℕ) : ℝ := (∑ i, row i * binaryEntropy (i.val / 4)) / ∑ i, row i

theorem ex_eq_rowAverage (square : Fintype.card Corner = 4) {cases : Finset Ω} (nonempty : cases.Nonempty)
    (isOne : Ω → Corner → Prop) [DecidableRel isOne] {row : Fin 5 → ℕ} (counted : tally cases isOne = row) :
    ((unifOn cases nonempty).ex fun ω => binaryEntropy (#{u | isOne ω u} / Fintype.card Corner)) = rowAverage row := by
  have sorted (g : ℕ → ℝ) : ∑ ω ∈ cases, g #{u | isOne ω u} = ∑ i, row i * g i := by
    rw [← sum_fiberwise_of_maps_to' (t := range 5) fun ω _ => mem_range_succ_iff.2 (square ▸ card_le_univ _), sum_range]
    simp [← counted, tally]
  rw [ex_unifOn, square, rowAverage, cast_card]
  exact congrArg₂ _ (sorted fun i => binaryEntropy (i / 4)) ((sorted fun _ => 1).trans (by simp))

/-- The uncertainty is 0 for no corner or all four, 1 for two corners, and 0.811 for one or three. -/
theorem rowAverage_eq : ∃ h : ℝ, 0.811 < h ∧ h < 0.8113 ∧
    ∀ row, rowAverage row = ((row 1 + row 3) * h + row 2) / (row 0 + row 1 + row 2 + row 3 + row 4) := by
  refine ⟨binaryEntropy (1 / 4), by numerical, by numerical, fun row => ?_⟩
  have symmetric := binaryEntropy_one_sub (1 / 4)
  norm_num [rowAverage, Fin.sum_univ_five] at symmetric ⊢
  rw [symmetric, binaryEntropy_half]
  ring

/-- **Table 1, the counts.** Out of 81 squares, how many have our bit, or the flipped bit, equal to 1 at 0, …, 4 corners. -/
theorem tally_of_square :
    tally univ (fun (ψ : Str 2 → F3) u => pattern 1 (balance ψ) u = 1) = ![18, 24, 36, 0, 3] ∧
    tally univ (fun (ψ : Str 2 → F3) u => pattern 1 ψ u = 1) = ![16, 32, 24, 8, 1] ∧
    tally univ (fun (ψ : Str 2 → F3) u => pattern 0 (balance ψ) u = 1) = ![6, 36, 18, 21, 0] ∧
    tally univ (fun (ψ : Str 2 → F3) u => pattern 0 ψ u = 1) = ![8, 28, 30, 13, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Table 1, the averages.** For a square, our bit has 0.685 bits of entropy if the directions are zero-sum, and 0.697 if they are not.
The flipped bit has 0.793 and 0.781. -/
theorem uncertainty_of_square :
    round (1000 * uncertainty (idealPattern 2 1 1)) = 685 ∧ round (1000 * uncertainty (idealPattern 2 0 1)) = 697 ∧
    round (1000 * uncertainty (idealPattern 2 1 0)) = 793 ∧ round (1000 * uncertainty (idealPattern 2 0 0)) = 781 := by
  have count (v b : F2) (row : Fin 5 → ℕ)
      (counted : tally univ (fun (ψ : Str 2 → F3) u => pattern b (if v = 1 then balance ψ else ψ) u = 1) = row) :
      uncertainty (idealPattern 2 v b) = rowAverage row := by
    rw [uncertainty, idealPattern, ex_law, unif_eq_unifOn]
    exact ex_eq_rowAverage rfl _ _ counted
  rw [count 1 1 ![18, 24, 36, 0, 3] (by decide +kernel), count 0 1 ![16, 32, 24, 8, 1] (by decide +kernel),
    count 1 0 ![6, 36, 18, 21, 0] (by decide +kernel), count 0 0 ![8, 28, 30, 13, 2] (by decide +kernel)]
  obtain ⟨h, lower, upper, average⟩ := rowAverage_eq
  simp only [average, round_eq_iff, Set.mem_Ico, Matrix.cons_val]
  norm_num
  and_intros <;> linarith

/-- The first two rows again, with the corners numbered around the square. -/
theorem gap_for_a_square : GapForASquare := by
  have entropy (values : Law (Fin 4 → F3)) : entropyAtOurCorner values = _ := condEntropy_at_corner values fun φ u => φ u = 0
  have possible : Finset.Nonempty {φ : Fin 4 → F3 | φ 0 - φ 1 + φ 2 - φ 3 = 0} := ⟨0, by simp⟩
  rw [GapForASquare, entropy, entropy, unif_cond _ possible, unif_eq_unifOn,
    ex_eq_rowAverage (row := ![16, 32, 24, 8, 1]) rfl _ _ (by decide +kernel),
    ex_eq_rowAverage (row := ![6, 8, 12, 0, 1]) rfl _ _ (by decide +kernel)]
  obtain ⟨h, lower, upper, average⟩ := rowAverage_eq
  simp only [average, round_eq_iff, Set.mem_Ico, Matrix.cons_val]
  norm_num
  and_intros <;> linarith

end Mod2Mod3
