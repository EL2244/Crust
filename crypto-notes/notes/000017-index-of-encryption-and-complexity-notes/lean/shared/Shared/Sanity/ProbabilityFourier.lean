import Shared.Probability.Fourier.Bias
import Shared.Probability.Fourier.Comparison
import Shared.Probability.Fourier.Degree
import Shared.Probability.Fourier.Noise

/-!
# Fourier analysis on the cube

Tests of `Cube.coeff`, `Cube.DegreeLE`, the weights at a level, `Cube.influence`, `Cube.noiseOp` and `Law.SmallBias`. They
give the spectra of AND, majority and parities, the factors that appear for the values 0 and 1 in place of signs, and
the sign convention for characters.
-/

noncomputable section

namespace Shared.Sanity.ProbabilityFourier

open Real

variable {ι : Type*}

/-! ## Spectra -/

/-- The AND of two bits, as a sign, is `1/2 + x₀/2 + x₁/2 - x₀x₁/2`. -/
theorem coeff_and :
    let f (x : Fin 2 → Bool) : ℝ := bitSign (x 0 && x 1)
    Cube.coeff f ∅ = 1 / 2 ∧ Cube.coeff f {0} = 1 / 2 ∧ Cube.coeff f {1} = 1 / 2 ∧ Cube.coeff f {0, 1} = -1 / 2 := by
  have sum (g : (Fin 2 → Bool) → ℝ) :
      ∑ x, g x = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
    rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change g ![true, true] + g ![true, false] + (g ![false, true] + g ![false, false]) = _
    ring
  simp only [Cube.coeff, ex_unif, sum, Cube.chi]
  norm_num

/-- The mean over the eight points of the cube. -/
theorem ex_cube_three (φ : (Fin 3 → Bool) → ℝ) : (unif (Fin 3 → Bool)).ex φ =
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, φ ![a, b, c]) / 8 := by
  have bijective : Function.Bijective fun x : Bool × Bool × Bool => ![x.1, x.2.1, x.2.2] := by decide
  rw [← ex_unif_comp (law_bijective bijective), ex_unif]
  norm_num [Fintype.sum_prod_type]

/-- The majority of three bits, as a sign. -/
def majority (x : Fin 3 → Bool) : ℝ := bitSign (x 0 && x 1 || x 0 && x 2 || x 1 && x 2)

/-- Coefficients of `Maj₃ = (x₀ + x₁ + x₂ - x₀ x₁ x₂) / 2` at each level. Each bit has influence 1/2. -/
theorem majority_coeff :
    Cube.coeff majority ∅ = 0 ∧ (∀ i, Cube.coeff majority {i} = 1 / 2) ∧ Cube.coeff majority {0, 1} = 0 ∧
      Cube.coeff majority Finset.univ = -1 / 2 ∧ ∀ i, Cube.influence majority i = 1 / 2 := by
  refine ⟨?_, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · simp [ex_cube_three, majority]
  · fin_cases i <;> simp [Cube.coeff, ex_cube_three, majority] <;> norm_num
  · simp [Cube.coeff, Cube.chi, ex_cube_three, majority]
  · simp [Cube.coeff, Cube.chi, ex_cube_three, majority, Fin.prod_univ_three]
    norm_num
  · fin_cases i <;> simp [Cube.influence, Cube.flipAt, BitType.toBool, ex_cube_three, majority] <;> norm_num

/-- The majority of three bits has weight 3/4 and Fourier growth 3/2 at level 1, and its degree is not below 3. -/
theorem majority_levels :
    Cube.levelWeight majority 1 = 3 / 4 ∧ Cube.levelL1 majority 1 = 3 / 2 ∧ ¬Cube.DegreeLE majority 2 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · norm_num [Cube.levelWeight_one, majority_coeff.2.1]
  · norm_num [Cube.levelL1, Finset.powersetCard_one, majority_coeff.2.1]
  · have := h Finset.univ (by decide)
    norm_num [majority_coeff.2.2.2.1] at this

/-- The parity of the bits in `S` has degree exactly `|S|`. -/
theorem degreeLE_chi_iff {B : Type} [BitType B] [Finite B] [Nonempty B] [Fintype ι] (S : Finset ι) (d : ℕ) :
    Cube.DegreeLE (fun x : ι → B => Cube.chi S x) d ↔ S.card ≤ d := by
  classical
  refine ⟨fun h => not_lt.1 fun lt => ?_, (Cube.degreeLE_chi S).mono⟩
  simpa [Cube.coeff_chi] using h S lt

/-- The parity of the bits in `S` has all its Fourier mass at level `|S|`. -/
theorem levels_chi [Fintype ι] [DecidableEq ι] (S : Finset ι) (k : ℕ) :
    Cube.levelL1 (fun x : ι → Bool => Cube.chi S x) k = (if S.card = k then 1 else 0) ∧
      Cube.levelWeight (fun x : ι → Bool => Cube.chi S x) k = if S.card = k then 1 else 0 := by
  simp [Cube.levelL1, Cube.levelWeight, Cube.coeff_chi, apply_ite abs, Finset.mem_powersetCard]

/-- The noise operator shrinks a parity by `ρ ^ |S|`. -/
theorem noiseOp_chi [Fintype ι] [DecidableEq ι] (ρ : ℝ) (S : Finset ι) (x : ι → Bool) :
    Cube.noiseOp ρ (fun x => Cube.chi S x) x = ρ ^ S.card * Cube.chi S x := by
  simp [Cube.noiseOp, Cube.coeff_chi]

/-- For the values 0 and 1 in place of signs, the influence is a quarter of the probability that the flip matters, and
the coefficients other than the mean are halved and change sign. -/
theorem zero_one_values [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    (∀ i, Cube.influence (fun x => if f x then 1 else 0) i =
      ((unif (ι → Bool)).pr fun x => f (Cube.flipAt i x) ≠ f x) / 4) ∧
    ∀ S ≠ ∅, Cube.coeff (fun x => if f x then 1 else 0) S = -Cube.coeff (fun x => bitSign (f x)) S / 2 := by
  refine ⟨fun i => ?_, fun S ne => ?_⟩
  · rw [← Cube.influence_bitSign, Cube.influence, Cube.influence, ← Law.ex_div_const]
    exact Law.ex_congr _ fun x => by cases f x <;> cases f (Cube.flipAt i x) <;> norm_num
  · have : (fun x => if f x then 1 else 0 : (ι → Bool) → ℝ) = fun x => 1 / 2 - 1 / 2 * bitSign (f x) :=
      funext fun x => by cases f x <;> norm_num
    rw [this, Cube.coeff_sub, Cube.coeff_const, Cube.coeff_const_mul, ite_eq_right ne]
    ring

/-! ## Bias -/

/-- A law is `ε`-biased exactly when each nonzero linear test is 1 with probability within `ε / 2` of 1/2. -/
theorem smallBias_iff [Fintype ι] (μ : Law (ι → ZMod 2)) (ε : ℝ) :
    μ.SmallBias ε ↔ ∀ y, y ≠ 0 → |μ.pr (y ⬝ᵥ · = 1) - 1 / 2| ≤ ε / 2 := by
  refine forall₂_congr fun y _ => ?_
  rw [Law.bias_eq_pr, abs_le, abs_le]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- Bias 0 means uniform. -/
theorem smallBias_zero_iff [Fintype ι] {μ : Law (ι → ZMod 2)} : μ.SmallBias 0 ↔ μ = unif (ι → ZMod 2) := by
  classical
  refine ⟨fun h => Law.eq_unif_of_bias_eq_zero fun y ne => abs_nonpos_iff.1 (h y ne), fun h y ne => ?_⟩
  rw [h, bias_unif, ite_eq_right ne, abs_zero]

/-- A law on which some nonzero linear test always gives 0 is not `ε`-biased for any `ε < 1`. -/
theorem not_smallBias [Fintype ι] {μ : Law (ι → ZMod 2)} {y : ι → ZMod 2} (ne : y ≠ 0)
    (h : ∀ x ∈ μ.support, y ⬝ᵥ x = 0) {ε : ℝ} (lt : ε < 1) : ¬μ.SmallBias ε := fun small => by
  have := small y ne
  rw [Law.bias_eq_pr, Law.pr_eq_zero_iff.2 fun x hx => by rw [h x hx]; exact zero_ne_one] at this
  norm_num at this
  linarith

/-! ## Characters -/

/-- The sign of a bit is the standard character of `ℤ/2`. -/
theorem stdAddChar_two (b : ZMod 2) : ZMod.stdAddChar b = (bitSign b : ℂ) := by
  rw [ZMod.stdAddChar_eq_exp_val]
  fin_cases b
  · change Complex.exp (2 * π * Complex.I * ((0 : ZMod 2).val : ℕ) / (2 : ℕ)) = (bitSign (0 : ZMod 2) : ℂ)
    simp
  · change Complex.exp (2 * π * Complex.I * ((1 : ZMod 2).val : ℕ) / (2 : ℕ)) = (bitSign (1 : ZMod 2) : ℂ)
    rw [bitSign_one, show (1 : ZMod 2).val = 1 from rfl,
      show (2 * π * Complex.I * (1 : ℕ) / (2 : ℕ) : ℂ) = π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num

/-- Over `ℤ/2` the bias is the characteristic function, and the two kinds of Fourier coefficient agree. -/
theorem binary_eq_abelian [Fintype ι] [DecidableEq ι] (μ : Law (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) (y : ι → ZMod 2) :
    μ.charFun (ZMod.stdAddChar.dot y) = μ.bias y ∧
      AddChar.coeff (fun x => (f x : ℂ)) (ZMod.stdAddChar.dot y) = Cube.coeffAt f y := by
  constructor
  · rw [Law.bias, ← Law.cex_ofReal]
    exact μ.cex_congr fun x => by rw [AddChar.dot_apply, stdAddChar_two]
  · rw [AddChar.coeff_eq_cex, Cube.coeffAt, ← Law.cex_ofReal]
    exact Law.cex_congr _ fun x => by rw [AddChar.dot_apply, stdAddChar_two, Complex.conj_ofReal, Complex.ofReal_mul]

/-- The sign convention: on `ℤ/4` the point mass at 1 has the characteristic value `i`, and its indicator has the
Fourier coefficient `-i / 4`. -/
theorem sign_convention :
    (Law.pure (1 : ZMod 4)).charFun ZMod.stdAddChar = Complex.I ∧
      AddChar.coeff (fun x : ZMod 4 => if x = 1 then 1 else 0) ZMod.stdAddChar = -Complex.I / 4 := by
  have one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    rw [ZMod.stdAddChar_eq_exp_val, show (1 : ZMod 4).val = 1 from rfl,
      show (2 * π * Complex.I * (1 : ℕ) / (4 : ℕ) : ℂ) = π / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  exact ⟨(Law.charFun_pure _ _).trans one, by simp [AddChar.coeff, one]⟩

end Shared.Sanity.ProbabilityFourier
