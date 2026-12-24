import CipherToDecoding.Cipher.Degree
import Shared.Probability.Fourier.Bias

/-!
# Sums of monomials over a group of plaintexts

A monomial in random bits is biased, but the sum of the vectors `mon P` over enough random plaintexts is nearly uniform.
This is the statistical half of Lemma 10.6(b).
-/

namespace CipherToDecoding
open Complexity Finset Matrix

/-- An event of probability `1 / N` is missed `N k` times with probability at most `2 ^ (-k)`. -/
theorem one_sub_inv_pow_le {N : ℕ} (pos : 0 < N) (k : ℕ) : (1 - 1 / N : ℝ) ^ (N * k) ≤ 1 / 2 ^ k := by
  have one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 pos
  rw [pow_mul, ← _root_.one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ one N.cast_nonneg)) N)
    ((Real.one_sub_div_pow_le_exp_neg one).trans Real.exp_neg_one_lt_half.le) k

variable {n : ℕ} [NeZero n]

/-- The law of the sum of `mon P` over `m` uniform plaintexts. -/
noncomputable def sumOfMonomials (n d m : ℕ) [NeZero n] : Law (Monomial n d → F2) :=
  law fun P : Fin m → Block n => ∑ j, mon d (P j)

theorem bias_sumOfMonomials {d : ℕ} {ψ : Monomial n d → F2} (h : ψ ≠ 0) (m : ℕ) :
    |(sumOfMonomials n d m).bias ψ| ≤ (1 - 2 / 2 ^ d) ^ m := by
  have single : |(law (mon (n := n) d)).bias ψ| ≤ 1 - 2 / 2 ^ d := by
    have zero := pr_mon_dotProduct_le h 0
    have one := pr_mon_dotProduct_le h 1
    rw [Law.pr_congr _ fun P => (F2.ne_one_iff (c := mon d P ⬝ᵥ ψ)).symm, Law.pr_not] at zero
    rw [Law.bias_eq_pr, pr_law, abs_le, div_eq_mul_one_div 2]
    simp only [dotProduct_comm ψ]
    constructor <;> linarith
  have sum : sumOfMonomials n d m = (Law.pi fun _ : Fin m => law (mon (n := n) d)).map fun x => ∑ j, x j := by
    rw [← law_pi_eq_pi, law_map]
    rfl
  rw [sum, Law.bias_sum, prod_const, abs_pow, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (abs_nonneg _) single m

/-- A group of `2 ^ d k` plaintexts makes the sum uniform, if `k` is well above the number of monomials. -/
theorem close_sumOfMonomials {d : ℕ} (pos : 0 < d) (k : ℕ) :
    Close (2 ^ (n + 1) ^ d / 2 ^ k) (sumOfMonomials n d (2 ^ d * k)) (unif _) := by
  have two : (2 : ℝ) ≤ 2 ^ d := le_self_pow₀ one_le_two pos.ne'
  have bias : (sumOfMonomials n d (2 ^ d * k)).SmallBias (1 / 2 ^ k) := fun ψ h =>
    (bias_sumOfMonomials h _).trans <| le_trans
      (pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one (by positivity)).2 two)) (by push_cast; gcongr; norm_num) _)
      (one_sub_inv_pow_le (Nat.two_pow_pos d) k)
  refine (bias.close_unif (by positivity)).mono
    ((half_le_self (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).trans ?_)
  rw [mul_one_div]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by positivity)
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (card_monomial_le.trans (by omega))

end CipherToDecoding
