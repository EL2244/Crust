import TwoWeak.Background.Haar
import TwoWeak.Unitaries.Weights
import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.Spectral

/-!
# A Poincaré inequality on the unitary group

A polynomial of slope `L` on `U(N)`, of any degree, is on average within `L √(12/N)` of its mean. The paper takes such
concentration from the Gaussian tail bound in Meckes's book. It needs only the average, which has the following algebraic proof.

The *energy* of a polynomial is the mean squared length of its gradient. Let `f` be homogeneous, with a nonzero weight in column
`a`. For each `b`, the derivatives along the matrix units `(a, b)` and `(b, a)` have a commutator that reads off the weight, so
they cannot both be small unless column `b` has the same weight, and then the derivative along `(b, b)` is large. As there are
`N` choices of `b`, the energy of `f` is at least `N/3` times its mean square.

So a polynomial with little energy is mostly of weight zero, and hardly changes when `U` is multiplied by a diagonal unitary.
But every unitary is diagonal in some basis, and a function that is close to all its translates is close to its mean.
-/

noncomputable section
namespace TwoWeak.Poincare
open Finset Matrix MeasureTheory Shared.Quantum
open scoped ComplexStarModule
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℤ} {f : unitaryGroup ι ℂ → ℂ} {f' : Op ι → unitaryGroup ι ℂ → ℂ} {L : ℝ}

/-- The spectral theorem for normal matrices. -/
theorem exists_diagonal (X : Op ι) [IsStarNormal X] : ∃ (V : unitaryGroup ι ℂ) (d : ι → ℂ), V.1ᴴ * X * V.1 = diagonal d := by
  obtain ⟨V, unitary, d, diagonalizes⟩ := exists_simultaneous_diagonalization (A := fun i => (![ℜ X, ℑ X] i).1)
    (fun i => (![ℜ X, ℑ X] i).2) (by simp [(Commute.realPart_imaginaryPart X).eq])
  have re : Vᴴ * (ℜ X).1 * V = _ := (diagonalizes 0).conj_eq
  have im : Vᴴ * (ℑ X).1 * V = _ := (diagonalizes 1).conj_eq
  refine ⟨⟨V, unitary⟩, fun i => d 0 i + Complex.I * d 1 i, ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart X, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, re, im, ← diagonal_smul,
    diagonal_add]
  rfl

/-! ## Different weights are orthogonal -/

def meanSquare (f : unitaryGroup ι ℂ → ℂ) : ℝ := ∫ U, ‖f U‖ ^ 2 ∂haar _

theorem meanSquare_nonneg (f : unitaryGroup ι ℂ → ℂ) : 0 ≤ meanSquare f := integral_nonneg fun _ => sq_nonneg _

theorem meanSquare_const_mul (c : ℂ) : (meanSquare fun U => c * f U) = ‖c‖ ^ 2 * meanSquare f := by
  simp only [meanSquare, norm_mul, mul_pow, integral_const_mul]

theorem coe_meanSquare (f : unitaryGroup ι ℂ → ℂ) : meanSquare f = ∫ U, star (f U) * f U ∂haar _ := by
  simp [meanSquare, ← integral_complex_ofReal, Complex.conj_mul']

/-- A function of nonzero weight is negated by some translation, so its mean is zero. -/
theorem HasWeight.integral_eq_zero (h : HasWeight w f) (nonzero : w ≠ 0) : ∫ U, f U ∂haar _ = 0 :=
  let ⟨t, negates⟩ := exists_character_eq_neg_one nonzero
  integral_eq_zero_of_mul_right_eq_neg (g := t.unitary) fun U => by rw [h U t, negates, neg_one_mul]

/-- Pythagoras's theorem for parts of different weights. -/
theorem meanSquare_sum (s : Finset (ι → ℤ)) {g : (ι → ℤ) → unitaryGroup ι ℂ → ℂ} (shift : ι → ℤ)
    (weight : ∀ w, HasWeight (w + shift) (g w)) (continuous : ∀ w, Continuous (g w)) :
    (meanSquare fun U => ∑ w ∈ s, g w U) = ∑ w ∈ s, meanSquare (g w) := by
  have each (w v) : Integrable (fun U => star (g w U) * g v U) (haar _) := integrable_of_continuous (by fun_prop)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, coe_meanSquare, star_sum, sum_mul_sum]
  rw [integral_finsetSum s fun w _ => integrable_finsetSum s fun v _ => each w v]
  refine sum_congr rfl fun w mem => (integral_finsetSum s fun v _ => each w v).trans (sum_eq_single_of_mem w mem fun v _ ne => ?_)
  exact ((weight w).conj.mul (weight v)).integral_eq_zero fun zero => ne (add_right_cancel (neg_add_eq_zero.1 zero)).symm

/-! ## Integration by parts -/

namespace HasDerivative

theorem continuous' (h : HasDerivative f f') (X : Op ι) : Continuous (f' X) :=
  let ⟨_, second, _⟩ := h.exists_second; (second X).continuous

theorem integrable' (h : HasDerivative f f') (X : Op ι) : Integrable (f' X) (haar _) := integrable_of_continuous (h.continuous' X)

/-- A diagonal derivative kills the part of weight zero, and the other parts have mean zero. -/
theorem integral_diagonal (h : HasDerivative f f') (d : ι → ℂ) : ∫ U, f' (diagonal d) U ∂haar _ = 0 := by
  obtain ⟨s, g, g', parts, rfl, rfl⟩ := h.exists_parts
  refine (integral_finsetSum s fun w _ => (parts w).derivative.integrable' _).trans (sum_eq_zero fun w _ => ?_)
  simp only [(parts w).euler, integral_const_mul]
  obtain rfl | nonzero := eq_or_ne w 0
  · simp
  · rw [(parts w).weight.integral_eq_zero nonzero, mul_zero]

/-- A derivative has mean zero. Each direction is a combination of two Hermitian ones, and these are diagonal in some basis. -/
theorem integral_eq_zero (h : HasDerivative f f') (X : Op ι) : ∫ U, f' X U ∂haar _ = 0 := by
  have hermitian (Y : selfAdjoint (Op ι)) : ∫ U, f' Y U ∂haar _ = 0 := by
    obtain ⟨V, d, diagonal⟩ := exists_diagonal Y.1
    have back : V⁻¹.1ᴴ * (V.1ᴴ * Y.1 * V.1) * V⁻¹.1 = Y := by
      have cancel : V.1 * V.1ᴴ = 1 := V.2.2
      change V.1ᴴᴴ * _ * V.1ᴴ = Y.1
      rw [conjTranspose_conjTranspose, ← mul_assoc, ← mul_assoc, cancel, one_mul, mul_assoc, cancel, mul_one]
    rw [← integral_mul_right_eq_self _ V⁻¹]
    simpa only [← diagonal, back] using (h.translate V⁻¹).integral_diagonal d
  rw [← realPart_add_I_smul_imaginaryPart X]
  simp only [h.map_add]
  rw [integral_add (h.integrable' _) (h.integrable' _)]
  simp only [h.map_smul, integral_const_mul, hermitian, mul_zero, add_zero]

/-- The derivative along `Xᴴ` is the adjoint of the derivative along `X`. -/
theorem by_parts (h : HasDerivative f f') {X : Op ι} {f''} (second : HasDerivative (f' X) f'') :
    meanSquare (f' X) = ∫ U, star (f U) * f'' Xᴴ U ∂haar _ := by
  have zero := (h.conj.mul second).integral_eq_zero Xᴴ
  simp only [conjTranspose_conjTranspose, neg_mul, neg_add_eq_sub] at zero
  rwa [integral_sub (integrable_of_continuous (h.continuous.star.fun_mul (second.continuous' Xᴴ)))
    (integrable_of_continuous (second.conj.mul second).continuous), sub_eq_zero, eq_comm, ← coe_meanSquare] at zero

/-- So the sizes of these two derivatives differ by a term that involves only their commutator. -/
theorem meanSquare_sub (h : HasDerivative f f') (X : Op ι) :
    meanSquare (f' Xᴴ) - meanSquare (f' X) = ∫ U, star (f U) * f' (X * Xᴴ - Xᴴ * X) U ∂haar _ := by
  obtain ⟨f'', second, bracket⟩ := h.exists_second
  have each (Y Z) := integrable_of_continuous (μ := haar _) (h.continuous.star.fun_mul ((second Y).continuous' Z))
  simp only [h.by_parts (second _), bracket, mul_sub, conjTranspose_conjTranspose, integral_sub (each _ _) (each _ _)]

end HasDerivative

/-! ## Energy -/

/-- The mean squared length of the gradient. -/
def energy (f' : Op ι → unitaryGroup ι ℂ → ℂ) : ℝ := ∑ a, ∑ b, meanSquare (f' (single a b 1))

theorem HasDerivative.energy_le (h : HasDerivative f f') (slope : ∀ X U, ‖f' X U‖ ≤ L * X.frobeniusNorm) : energy f' ≤ L ^ 2 := by
  have each (p : ι × ι) : Integrable (fun U => ‖f' (single p.1 p.2 1) U‖ ^ 2) (haar _) :=
    integrable_of_continuous ((h.continuous' _).norm.pow 2)
  suffices pointwise : ∀ U, ∑ p : ι × ι, ‖f' (single p.1 p.2 1) U‖ ^ 2 ≤ L ^ 2 by
    have mean := integral_mono (integrable_finsetSum univ fun p _ => each p) (integrable_const _) pointwise
    rw [integral_finsetSum _ fun p _ => each p] at mean
    simpa [energy, meanSquare, Fintype.sum_prod_type] using mean
  intro U
  let steepest : Op ι := of fun a b => star (f' (single a b 1) U)
  have length : ∑ p : ι × ι, ‖f' (single p.1 p.2 1) U‖ ^ 2 = steepest.frobeniusNorm ^ 2 := by
    simp [frobeniusNorm_sq, steepest, Fintype.sum_prod_type]
  have ascent : (f' steepest U).re = steepest.frobeniusNorm ^ 2 := by
    rw [h.eq_sum, ← length, Fintype.sum_prod_type]
    simp [steepest, Complex.sq_norm, Complex.normSq_apply]
  linarith [(Complex.re_le_norm _).trans (slope steepest U), sq_nonneg (L - steepest.frobeniusNorm)]

/-- **The spectral gap.** A nonzero weight costs energy of order `N`. -/
theorem IsHomogeneous.le_energy (h : IsHomogeneous w f f') (nonzero : w ≠ 0) : Fintype.card ι * meanSquare f ≤ 3 * energy f' := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 nonzero
  let e (a b : ι) : ℝ := meanSquare (f' (single a b 1))
  have nonneg (a b) : 0 ≤ e a b := meanSquare_nonneg _
  have diagonal (b) : e b b = w b ^ 2 * meanSquare f := by
    have euler : f' (single b b 1) = fun U => w b * f U := funext fun U => by simp [← diagonal_single, h.euler, Pi.single_apply]
    simp [e, euler, meanSquare_const_mul]
  have commutator (b) : e b a - e a b = (w a - w b) * meanSquare f := by
    have euler (U) : f' (single a a 1 - single b b 1) U = (w a - w b) * f U := by
      simp [← diagonal_single, h.euler, Pi.single_apply, mul_sub]
    have difference := h.derivative.meanSquare_sub (single a b 1)
    simp only [conjTranspose_single, star_one, single_mul_single_same, mul_one, euler, mul_left_comm (star _), integral_const_mul,
      ← coe_meanSquare] at difference
    exact_mod_cast difference
  have each (b) : meanSquare f ≤ e a b + e b a + e b b := by
    have square := meanSquare_nonneg f
    have large : 1 ≤ w b ^ 2 ∨ 1 ≤ w a - w b ∨ 1 ≤ w b - w a := by
      obtain same | ne := eq_or_ne (w a) (w b)
      exacts [.inl (sq_pos_of_ne_zero (same ▸ ha : w b ≠ 0)), .inr (by omega)]
    have large : (1 : ℝ) ≤ w b ^ 2 ∨ (1 : ℝ) ≤ w a - w b ∨ (1 : ℝ) ≤ w b - w a := by exact_mod_cast large
    obtain large | large | large := large <;>
      linarith [le_mul_of_one_le_left square large, diagonal b, commutator b, nonneg a b, nonneg b a, nonneg b b]
  have one_per_row (c : ι → ι) : ∑ b, e b (c b) ≤ energy f' :=
    sum_le_sum fun b _ => single_le_sum (fun c _ => nonneg b c) (mem_univ _)
  have row : ∑ b, e a b ≤ energy f' := single_le_sum (fun a _ => sum_nonneg fun b _ => nonneg a b) (mem_univ a)
  have total := sum_le_sum fun b (_ : b ∈ univ) => each b
  simp only [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib] at total
  linarith [one_per_row fun _ => a, one_per_row fun b => b]

/-! ## Translations move a polynomial very little -/

/-- A diagonal unitary fixes the part of weight zero, and the other parts are small. -/
theorem HasDerivative.steady_on_torus (h : HasDerivative f f') (t : Torus ι) :
    Fintype.card ι * (meanSquare fun U => f (U * t.unitary) - f U) ≤ 12 * energy f' := by
  obtain ⟨s, g, g', parts, rfl, rfl⟩ := h.exists_parts
  have moved (w) := (IsHomogeneous.const (character w t - 1)).mul (parts w)
  have each (w) : Fintype.card ι * (meanSquare fun U => (character w t - 1) * g w U) ≤ 12 * energy (g' w) := by
    rw [meanSquare_const_mul, mul_left_comm]
    obtain rfl | nonzero := eq_or_ne w 0
    · simpa [character_zero, energy] using sum_nonneg fun a _ => sum_nonneg fun b _ => meanSquare_nonneg (g' 0 (single a b 1))
    · have diameter : ‖character w t - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_character])
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) diameter 2) ((parts w).le_energy nonzero)
        (mul_nonneg (Nat.cast_nonneg _) (meanSquare_nonneg _)) (sq_nonneg 2)).trans_eq (by ring)
  calc _ = ∑ w ∈ s, Fintype.card ι * meanSquare fun U => (character w t - 1) * g w U := by
        rw [← mul_sum, ← meanSquare_sum s 0 (fun w => (moved w).weight.cast (add_comm ..))
          fun w => (moved w).derivative.continuous]
        simp only [(parts _).weight _ t, sub_mul, one_mul, sum_sub_distrib]
    _ ≤ 12 * ∑ w ∈ s, energy (g' w) := (sum_le_sum fun w _ => each w).trans (mul_sum ..).ge
    _ = _ := by
        have split (a b) := meanSquare_sum s _ (fun w => (parts w).shift a b) fun w => (parts w).derivative.continuous' _
        simp only [energy, split, sum_comm (s := s)]

/-- Any unitary is diagonal in some basis, and a change of basis keeps the slope. -/
theorem HasSlope.steady (h : HasSlope L f) (W : unitaryGroup ι ℂ) :
    Fintype.card ι * (meanSquare fun U => f (U * W) - f U) ≤ 12 * L ^ 2 := by
  obtain ⟨f', h, slope⟩ := h
  obtain ⟨V, d, diagonalizes⟩ := exists_diagonal W.1
  have unitary : (diagonal d)ᴴ * diagonal d = 1 := diagonalizes ▸ (V⁻¹ * W * V).2.1
  let t : Torus ι := fun a => ⟨d a, mem_sphere_zero_iff_norm.2 <| CStarRing.norm_of_mem_unitary <|
    Unitary.mem_iff_star_mul_self.2 (by simpa using congrFun₂ unitary a a)⟩
  have conjugate : t.unitary = V⁻¹ * W * V := Subtype.ext diagonalizes.symm
  have small := (h.translate V⁻¹).energy_le (L := L) fun X U => (slope _ _).trans_eq <| congrArg (L * ·) <| by
    change (V.1ᴴᴴ * X * V.1ᴴ).frobeniusNorm = _
    rw [conjTranspose_conjTranspose, frobeniusNorm_isometry_conj V.2.1]
  have same : (meanSquare fun U => f (U * t.unitary * V⁻¹) - f (U * V⁻¹)) = meanSquare fun U => f (U * W) - f U := by
    simpa [conjugate, mul_assoc, meanSquare] using
      integral_mul_right_eq_self (μ := haar _) (fun U => ‖f (U * W) - f U‖ ^ 2) V⁻¹
  linarith [same ▸ (h.translate V⁻¹).steady_on_torus t]

protected theorem HasSlope.continuous {p : unitaryGroup ι ℂ → ℝ} : (HasSlope L fun U => p U) → Continuous p
  | ⟨_, h, _⟩ => Complex.continuous_re.comp h.continuous

/-- **Concentration on the unitary group.** A real polynomial of slope `L` is on average within `L √(12/N)` of its mean. -/
theorem HasSlope.concentrated [Nonempty ι] {p : unitaryGroup ι ℂ → ℝ} (h : HasSlope L fun U => p U) :
    ∫ U, |p U - ∫ V, p V ∂haar _| ∂haar _ ≤ √(12 * L ^ 2 / Fintype.card ι) := by
  have continuous : Continuous p := h.continuous
  refine integral_abs_sub_integral_le continuous fun W => Real.le_sqrt_of_sq_le ?_
  refine ((Even.convexOn_pow even_two).map_integral_le (by fun_prop) isClosed_univ (by simp)
    (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop))).trans ?_
  rw [le_div_iff₀' (Nat.cast_pos.2 Fintype.card_pos)]
  simpa only [meanSquare, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h.steady W

end TwoWeak.Poincare
