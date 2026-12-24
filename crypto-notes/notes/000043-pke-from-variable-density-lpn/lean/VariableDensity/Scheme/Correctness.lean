import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.PublicKey.Repetition
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Fourier.Bias
import VariableDensity.Scheme.Parameters
import VariableDensity.Statements

/-!
# Decryption rarely fails (Lemma 3.4)

In each repetition the matrix cancels, and the receiver gets the message plus `2 h₀ + 1` noise bits. This is wrong with
probability at most `3/16`, and Hoeffding's inequality bounds the error of the majority.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Matrix

variable {N : ℕ}

/-- One repetition, as a scheme of its own. -/
def repetition (N : ℕ) : Encryption (Matrix (Fin N) (Fin N) F2 × Str N) (Str N) F2 (Str N × F2) where
  gen := genOnce N
  enc pk := encOnce pk.1 pk.2
  dec v c := some (c.2 + c.1 ⬝ᵥ v)

/-- The scheme is a majority vote of `N` independent repetitions. -/
theorem scheme_eq_vote (N : ℕ) : scheme N = (repetition N).vote (Fin N) := by
  simp only [Encryption.vote, majority, Fintype.card_fin]
  rfl

/-- The paper's equation `c + ⟨z', v⟩ = m + ⟨e, v'⟩ + ⟨e', v⟩ + e''`. -/
theorem matrix_cancels (H : Matrix (Fin N) (Fin N) F2) (v e v' e' : Str N) (e'' m : F2) :
    m + (H *ᵥ v + e) ⬝ᵥ v' + e'' + (Hᵀ *ᵥ v' + e') ⬝ᵥ v = m + (e ⬝ᵥ v' + (e' ⬝ᵥ v + e'')) := by
  rw [add_dotProduct, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm v']
  linear_combination CharTwo.add_self_eq_zero ((H *ᵥ v) ⬝ᵥ v')

/-- A secret picks out `h₀` noise bits, and their biases multiply. -/
theorem bias_on_secret (N : ℕ) :
    ((fixedWeight N (h₀ N)).ex fun v => (bernoulliBits (Fin N) (η₀ N)).ex fun e => bitSign (e ⬝ᵥ v)) =
      (1 - 2 * η₀ N) ^ h₀ N := by
  refine (Law.ex_congr_support _ fun v mem => ?_).trans (Law.ex_const _ _)
  rw [← (mem_support_fixedWeight (h₀_le N)).1 mem, ← bias_bernoulli (η₀_pos N).le (η₀_le_one N)]
  exact Law.ex_congr _ fun e => by rw [dotProduct_comm]

/-- One repetition errs when the sum of `2 h₀ + 1` noise bits is 1. -/
theorem repetition_error (N : ℕ) (m : F2) :
    ((repetition N).gen.ex fun keys => (repetition N).error keys m) = 1 / 2 - (1 - 2 * η₀ N) ^ (2 * h₀ N + 1) / 2 := by
  have wrong (e : F2) : (if some (m + e) ≠ some m then 1 else 0 : ℝ) = 1 / 2 - bitSign e / 2 := by
    rcases F2.eq_zero_or_one e with rfl | rfl <;> norm_num
  simp only [Encryption.error, Law.pr_eq]
  simp only [repetition, genOnce, encOnce, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, matrix_cancels, wrong,
    bitSign_add, Law.ex_sub, Law.ex_const, Law.ex_div_const, Law.ex_const_mul, Law.ex_mul_const]
  rw [(bernoulliBits (Fin N) (η₀ N)).ex_comm, bias_on_secret, ex_bernoulliBit_bitSign (η₀_pos N).le (η₀_le_one N)]
  generalize 1 - 2 * η₀ N = β
  ring

theorem repetition_correct (pos : 1 ≤ N) : (repetition N).Correct (3 / 16) := fun m => by
  have one : (1 : ℝ) ≤ h₀ N := Nat.one_le_cast.2 (one_le_h₀ pos)
  have low : η₀ N * (16 * h₀ N) ≤ 1 := (le_div_iff₀ (by linarith)).1 (η₀_between pos).2
  have single : η₀ N ≤ η₀ N * h₀ N := le_mul_of_one_le_right (η₀_pos N).le one
  have union := one_add_mul_le_pow (a := -(2 * η₀ N)) (by linarith [η₀_le_one N]) (2 * h₀ N + 1)
  rw [← sub_eq_add_neg] at union
  push_cast at union
  linarith [repetition_error N m]

theorem scheme_is_correct : SchemeIsCorrect := fun N => by
  rcases N.eq_zero_or_pos with rfl | pos
  · exact Encryption.correct_iff.2 fun m => (Law.pr_le_one _ _).trans (by simp)
  have edge : (repetition N).Correct (1 / 2 - 5 / 16) := (repetition_correct pos).mono (by norm_num)
  rw [scheme_eq_vote]
  refine (edge.vote (by norm_num)).mono ?_
  rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp, Fintype.card_fin]
  have : Real.log 2 * N ≤ 3 / 4 * N := mul_le_mul_of_nonneg_right (by numerical) N.cast_nonneg
  linarith [N.cast_nonneg (α := ℝ)]

end VariableDensity
