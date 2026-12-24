import Mod2Mod3.Cubes.Basic
import Mod2Mod3.Entropy.Basic
import Mod2Mod3.Entropy.Differences
import Mod2Mod3.Entropy.OneConstraint

/-! # The gap in entropy

Suppose that the values at the J corners of a cube are uniform, except that their alternating sum vanishes if the hidden
bit is 1. Our bit says whether the value at our corner is zero. To the key holder its entropy depends on how many of the
values are zero, and the constraint changes the mean by a J-th finite difference of the entropy function. Flipping our bit
at one corner reverses the sign of the change. So each value b of the hidden bit has a version of our bit whose entropy is
lower when the hidden bit is b. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Finset
open scoped fwdDiff

variable {a : ℕ}

/-- The corners at which the value is zero. For the label b = 0 the bit at the origin is flipped. -/
def pattern (b : F2) (φ : Str a → F3) : Str a → F2 := fun u => (if φ u = 0 then 1 else 0) + if u = 0 then 1 + b else 0

/-- Corrects the value at the origin so that the alternating sum is zero. If ψ is uniform, then the result is uniform
among the maps with this property. -/
def balance (ψ : Str a → F3) : Str a → F3 := fun u => ψ u - if u = 0 then altSum ψ else 0

/-- The pattern for the label b if the hidden bit is v and the values at the corners are uniform, except that their
alternating sum vanishes when v = 1. -/
def idealPattern (a : ℕ) (v b : F2) : Law (Str a → F2) :=
  law fun ψ : Str a → F3 => pattern b (if v = 1 then balance ψ else ψ)

/-- To balance uniform values is to condition on their alternating sum being zero. -/
theorem ex_balance (G : (Str a → F3) → ℝ) :
    ((unif (Str a → F3)).ex fun ψ => G (balance ψ)) = (unif (Str a → F3)).ex fun φ => (1 + excess (altSum φ)) * G φ := by
  -- Of the three ways to change the value at the origin, exactly one meets the condition.
  let change (t : F3) : Str a → F3 := fun u => if u = 0 then t else 0
  have shifted (ψ : Str a → F3) (t : F3) : altSum (ψ - change t) = altSum ψ - t := by
    simp [altSum, change, mul_sub]
  have one (ψ : Str a → F3) : ∑ t, (1 + excess (altSum (ψ - change t))) * G (ψ - change t) = 3 * G (balance ψ) := by
    refine (Fintype.sum_eq_single (altSum ψ) fun t other => ?_).trans (congrArg (· * G (balance ψ)) ?_)
    · simp [shifted, excess, sub_ne_zero.2 other.symm]
    · norm_num [shifted, excess]
  have invariant (t : F3) (g : (Str a → F3) → ℝ) : ((unif (Str a → F3)).ex fun ψ => g (ψ - change t)) = (unif _).ex g :=
    ex_unif_equiv (Equiv.subRight (change t)) g
  have total := congrArg (unif (Str a → F3)).ex (funext one)
  simp only [Law.ex_sum, invariant _ fun φ => (1 + excess (altSum φ)) * G φ] at total
  simpa [Law.ex_const_mul] using total.symm

/-- The exact value of the gap, as in Section 5.4. -/
theorem uncertainty_constrained (b : F2) : uncertainty (idealPattern a 1 b) = uncertainty (idealPattern a 0 b) +
    2 * bitSign (1 + b) / 3 ^ 2 ^ a * (Δ_[1])^[2 ^ a] (fun i : ℕ => binaryEntropy (i / (2 ^ a : ℕ))) 0 := by
  have corners : Fintype.card (Str a) = 2 ^ a := by simp
  let H (φ : Str a → F3) := binaryEntropy (#{u | pattern b φ u = 1} / Fintype.card (Str a))
  have free : uncertainty (idealPattern a 0 b) = (unif _).ex H := rfl
  have constrained : uncertainty (idealPattern a 1 b) = (unif _).ex fun ψ => H (balance ψ) := rfl
  have effect := ex_excess_eq_fwdDiff (character_ne_zero (1 : Str a)) (fun u => if u = 0 then 1 + b else 0) univ
    fun i => binaryEntropy (i / (2 ^ a : ℕ))
  rw [sum_ite_eq', ite_eq_left (mem_univ _), card_univ, corners] at effect
  rw [free, constrained, ex_balance, ← effect, ← Law.ex_add]
  simp only [H, add_mul, one_mul, card_filter, corners]
  rfl

/-- **Lemma 9.1.** For a cube with J = 2^a corners, the bit for the label b has less entropy if the hidden bit is b than if
it is not, by at least 18^-J. -/
theorem entropy_gap (pos : 0 < a) (b : F2) :
    1 / 18 ^ 2 ^ a ≤ uncertainty (idealPattern a (b + 1) b) - uncertainty (idealPattern a b b) := by
  have gap : uncertainty (idealPattern a (b + 1) b) - uncertainty (idealPattern a b b) =
      2 / 3 ^ 2 ^ a * -(Δ_[1])^[2 ^ a] (fun i : ℕ => binaryEntropy (i / (2 ^ a : ℕ))) 0 := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [zero_add, uncertainty_constrained, add_zero, bitSign_one]
      ring
    · rw [uncertainty_constrained, CharTwo.add_self_eq_zero, bitSign_zero]
      ring
  have negative := le_neg_of_le_neg (fwdDiff_binaryEntropy_le (even_two.pow_of_ne_zero pos.ne') (Nat.two_pow_pos a))
  calc (1 / 18 ^ 2 ^ a : ℝ) = 1 / 3 ^ 2 ^ a * (1 / 6 ^ 2 ^ a) := by rw [div_mul_div_comm, ← mul_pow]; norm_num
    _ ≤ _ := by rw [gap]; gcongr; norm_num

end Mod2Mod3
