import NumberPartitioning.Definitions.Scheme
import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean

/-! # The characters of `ZMod q` are the values of `𝐞` at positions -/

namespace NumberPartitioning
open Real
open scoped FourierTransform
open ZMod (stdAddChar)

theorem re_fourierChar (t : ℝ) : (𝐞 t : ℂ).re = cos (2 * π * t) := by rw [fourierChar_apply, Complex.exp_ofReal_mul_I_re]

variable {q : ℕ} [NeZero q]

theorem fourierChar_mul_position (x : ℤ) (a : ZMod q) : (𝐞 (x * position a) : ℂ) = stdAddChar ((x : ZMod q) * a) := by
  rw [show (x : ZMod q) * a = ((x * a.val : ℤ) : ZMod q) by simp, ZMod.stdAddChar_coe, fourierChar_apply, position]
  exact congrArg _ (by push_cast; ring)

theorem fourierChar_position (a : ZMod q) : (𝐞 (position a) : ℂ) = stdAddChar a := by
  simpa using fourierChar_mul_position 1 a

theorem fourierChar_mul_sub_position (x : ℤ) (t : ℝ) (a : ZMod q) :
    (𝐞 (x * (t - position a)) : ℂ) = 𝐞 (x * t) * stdAddChar (-((x : ZMod q) * a)) := by
  rw [← neg_mul, ← Int.cast_neg, ← fourierChar_mul_position, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, Int.cast_neg,
    neg_mul, mul_sub, sub_eq_add_neg]

end NumberPartitioning
