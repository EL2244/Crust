import ConcreteGap.Cut.Gaussian.Slope
import Shared.Probability.Gaussian.CentralLimit

/-!
# A short step of the flow on the scale Φ

A function with a small slope `ε`, mean `m` and variance `v` flows to `m (1 - v/2)`, up to terms of order `ε³`. Since `v ≤ ε²`, a
constant that is added to it survives at least as well as it would if the function were linear.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix

variable {ι : Type*} [Fintype ι] {A : ℝ}

/-- On a bounded interval the inverse of `Φ` is Lipschitz. -/
theorem mul_abs_sub_le_normalCDF {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) :
    normalPDF A * |b - a| ≤ |normalCDF b - normalCDF a| := by
  obtain ⟨c, between, slope⟩ := exists_sub_eq_mul_of_hasDerivAt (a := a) (b := b) fun x _ => hasDerivAt_normalCDF x
  have hc : c ^ 2 ≤ A ^ 2 := by
    rw [abs_le] at ha hb
    rcases Set.mem_uIcc.1 between with h | h <;> exact sq_le_sq' (by linarith) (by linarith)
  rw [slope, abs_mul, abs_of_pos (normalPDF_pos c), normalPDF_def, normalPDF_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (exp_le_exp.2 (by linarith)) (sqrt_nonneg _)) (abs_nonneg _)

/-- To second order, noise of variance `v` acts on `Φ` like shrinking the argument by the factor `1 - v/2`. -/
theorem abs_integral_normalCDF_sub_le {X : (ι → ℝ) → ℝ} {B m v ε : ℝ} (hX : Bounded B X)
    (mean : ∫ z, X z ∂stdGaussian ι = 0) (variance : ∫ z, X z ^ 2 ∂stdGaussian ι = v) (hm : |m| ≤ A) (v0 : 0 ≤ v)
    (hv : v ≤ ε ^ 2) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) :
    |∫ z, normalCDF (m + X z) ∂stdGaussian ι - normalCDF (m * (1 - v / 2))| ≤
      ∫ z, |X z| ^ 3 ∂stdGaussian ι + 2 * A ^ 3 * ε ^ 3 := by
  have mX := hX.measurable
  have growth := hX.linearGrowth
  have A0 := (abs_nonneg m).trans hm
  have noise := abs_integral_le_of_abs_le (μ := stdGaussian ι) (by integrable_by_growth) fun z =>
    abs_normalCDF_sub_taylor_le m (X z)
  rw [integral_sub (by integrable_by_growth) (by integrable_by_growth)] at noise
  repeat rw [integral_add (by integrable_by_growth) (by integrable_by_growth)] at noise
  simp only [integral_const_mul, mean, variance, integral_const, probReal_univ, one_smul] at noise
  have shrink := abs_normalCDF_sub_taylor_le m (-(m * (v / 2)))
  have size : |-(m * (v / 2))| ≤ A * ε ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (a := v / 2) (by positivity)]
    exact mul_le_mul hm (by linarith) (by positivity) A0
  have cube : |-(m * (v / 2))| ^ 3 ≤ A ^ 3 * ε ^ 3 := by
    linarith [pow_le_pow_left₀ (abs_nonneg _) size 3,
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ε0 ε1 (show 3 ≤ 6 by norm_num)) (pow_nonneg A0 3)]
  have square : |-m * normalPDF m / 2 * (-(m * (v / 2))) ^ 2| ≤ A ^ 3 * ε ^ 3 := by
    have factor : |-m * normalPDF m / 2| ≤ A := by
      rw [mul_div_assoc, abs_mul, abs_neg, abs_of_pos (half_pos (normalPDF_pos m))]
      exact (mul_le_of_le_one_right (abs_nonneg m) (by linarith [normalPDF_le_half m])).trans hm
    rw [abs_mul, abs_pow]
    linarith [mul_le_mul factor (pow_le_pow_left₀ (abs_nonneg _) size 2) (by positivity) A0,
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ε0 ε1 (show 3 ≤ 4 by norm_num)) (pow_nonneg A0 3)]
  rw [show m + -(m * (v / 2)) = m * (1 - v / 2) by ring] at shrink
  rw [abs_le]
  constructor <;> linarith [abs_le.1 noise, abs_le.1 shrink, abs_le.1 square]

/-- A function with slope `ε`, mean `m` and variance `v` flows to `m (1 - v/2)`, up to a multiple of `ε³`. -/
theorem exists_flow_near (ι : Type*) [Fintype ι] (A : ℝ) :
    ∃ C, ∀ (F : (ι → ℝ) → ℝ) (ε : ℝ), Bounded A F → HasSlope ε F → 0 ≤ ε → ε ≤ 1 →
      |flow normalCDF 1 F 0 - (∫ z, F z ∂stdGaussian ι) * (1 - (∫ z, centered F z ^ 2 ∂stdGaussian ι) / 2)| ≤ C * ε ^ 3 := by
  obtain ⟨K, third⟩ := exists_third_moment ι
  refine ⟨(K + 2 * A ^ 3) / normalPDF A, fun F ε hF slope ε0 ε1 => ?_⟩
  obtain ⟨B, hX⟩ := exists_bounded_centered hF
  have mean : |∫ z, F z ∂stdGaussian ι| ≤ A := abs_integral_le_const hF.abs_le
  have v0 : 0 ≤ ∫ z, centered F z ^ 2 ∂stdGaussian ι := integral_nonneg fun _ => sq_nonneg _
  have variance := slope.variance_le hF
  have near := abs_integral_normalCDF_sub_le hX (integral_centered hF) rfl mean v0 variance ε0 ε1
  have sum (x : ι → ℝ) : ∫ z, F z ∂stdGaussian ι + centered F x = F x := by unfold centered; ring
  simp only [sum] at near
  rw [← apply_flow_one (g := normalCDF) hF] at near
  have invert := mul_abs_sub_le_normalCDF
    (a := (∫ z, F z ∂stdGaussian ι) * (1 - (∫ z, centered F z ^ 2 ∂stdGaussian ι) / 2)) (by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, by linarith⟩)).trans mean
      linarith [pow_le_one₀ (n := 2) ε0 ε1]) ((bounded_flow normalCDF hF 1).abs_le 0)
  rw [div_mul_eq_mul_div, le_div_iff₀ (normalPDF_pos A)]
  linarith [third F A ε hF slope ε0]

theorem inv_sqrt_le {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) : (√(1 + ε ^ 2))⁻¹ ≤ 1 - ε ^ 2 / 2 + ε ^ 3 := by
  have root : 1 ≤ √(1 + ε ^ 2) := one_le_sqrt.2 (by linarith [sq_nonneg ε])
  have square : ε ^ 2 = √(1 + ε ^ 2) ^ 2 - 1 := by rw [sq_sqrt (by positivity)]; ring
  generalize √(1 + ε ^ 2) = r at root square
  have : r⁻¹ ≤ 1 - ε ^ 2 / 2 + (ε ^ 2) ^ 2 := by
    rw [square, ← one_div, div_le_iff₀ (by linarith)]
    linarith [mul_nonneg (sq_nonneg (r - 1)) (show 0 ≤ r * (r + 1) ^ 2 - (r + 2) / 2 by nlinarith [sq_nonneg r])]
  linarith [pow_le_pow_of_le_one ε0 ε1 (show 3 ≤ 4 by norm_num)]

/-- **A short step.** For a linear function there would be equality, with `C = 0`. -/
theorem exists_short_step (ι : Type*) [Fintype ι] (A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (F : (ι → ℝ) → ℝ) (ε u : ℝ), Bounded A F → HasSlope ε F → 0 ≤ ε → ε ≤ 1 → 0 ≤ u → u ≤ A →
      flow normalCDF 1 F 0 + u / √(1 + ε ^ 2) ≤ flow normalCDF 1 (fun x => F x + u) 0 + C * ε ^ 3 := by
  obtain ⟨C, near⟩ := exists_flow_near ι (2 * A)
  refine ⟨|2 * C + A|, abs_nonneg _, fun F ε u hF slope ε0 ε1 u0 uA => ?_⟩
  have before := near F ε (hF.mono (by linarith)) slope ε0 ε1
  have after := near _ ε ((hF.add_const u).mono (by rw [abs_of_nonneg u0]; linarith)) (slope.add_const u) ε0 ε1
  rw [centered_add_const hF, integral_add_const hF] at after
  rw [div_eq_mul_inv]
  linarith [abs_le.1 before, abs_le.1 after, mul_le_mul_of_nonneg_left (inv_sqrt_le ε0 ε1) u0,
    mul_le_mul_of_nonneg_left (slope.variance_le hF) u0, mul_le_mul_of_nonneg_right uA (pow_nonneg ε0 3),
    mul_le_mul_of_nonneg_right (le_abs_self (2 * C + A)) (pow_nonneg ε0 3)]

end ConcreteGap.Gaussian
