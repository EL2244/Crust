import FeistelBeyondBirthday.Middle.FewCollisions
import Shared.Algebra.Codes.SmallBias
import Shared.Probability.Fourier.Binary

/-! # A few shifts are nearly as good as all of them

The shifts come from the small-bias generator of Alon, Goldreich, Håstad and Peralta. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
open Cube

theorem smooths_of_smallBias {b : ℕ} {U : Law (Word b)} {η β : ℝ} (h : U.SmallBias η) (hβ : η ^ 2 ≤ β) : Smooths U β := by
  intro u
  have coeff (y) : coeffAt (fun x => U.ex fun e => u (x + e)) y = U.bias y * coeffAt u y := by
    simp only [coeffAt_ex U fun e x => u (x + e), coeffAt_comp_add, Law.ex_mul_const, Law.bias]
  rw [energy, energy, ← parseval_coeffAt, ← parseval_coeffAt]
  calc _ ≤ ∑ y, (β + if y = 0 then 1 else 0) * coeffAt u y ^ 2 := sum_le_sum fun y _ => by
        rw [coeff, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        split_ifs with hy
        · simpa [hy, Law.bias] using (sq_nonneg η).trans hβ
        · linarith [sq_le_sq' (abs_le.1 (h y hy)).1 (abs_le.1 (h y hy)).2]
    _ = _ := by simp [add_mul, sum_add_distrib, mul_sum]

/-- About `R` shifts smooth by a factor of about `R`. -/
theorem exists_shifts (b : ℕ) {R : ℝ} (hR : 1 ≤ R) : ∃ U : Law (Word b), #U.support ≤ 4 * R ∧ Smooths U (b ^ 2 / R) := by
  obtain ⟨m, lower, upper⟩ := exists_nat_pow_near hR (by norm_num : (1 : ℝ) < 4)
  obtain ⟨gen, small⟩ := SmallBias.exists_generator b m.succ_ne_zero
  refine ⟨law gen, ?_, smooths_of_smallBias (η := b / 2 ^ (m + 1)) (fun y hy => (small y hy).trans (by gcongr; linarith)) ?_⟩
  · have : #(law gen).support ≤ 4 ^ (m + 1) :=
      (card_le_card (t := univ.image gen) fun x => by simp).trans (card_image_le.trans (by simp [pow_mul]))
    have : (#(law gen).support : ℝ) ≤ 4 ^ (m + 1) := by exact_mod_cast this
    rw [pow_succ] at this
    linarith
  · rw [div_pow, pow_right_comm]
    gcongr
    norm_num [upper.le]

end Middle

end FeistelBeyondBirthday
