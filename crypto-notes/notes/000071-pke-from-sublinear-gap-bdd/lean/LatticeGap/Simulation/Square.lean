import LatticeGap.Gaussian.Forms
import Shared.LinearAlgebra.BlockDeterminant
/-!
# Completing the square (equation 9.3)

Let `v` be a Gaussian vector, and let `z` be `⟨v, x⟩` plus independent Gaussian noise. Then `z` is Gaussian, and given
`z`, the vector `v` is a shifted Gaussian that is narrower in one direction. If the added noise is at least as wide as
`⟨v, x⟩`, then the variance shrinks by at most half.
-/
noncomputable section
namespace LatticeGap
open Matrix Real

/-- The density `D_w` of the real Gaussian of width `w`. -/
def realDensity (w : ℝ) : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 (w ^ 2 / (2 * π)).toNNReal

theorem realDensity_eq {w : ℝ} (hw : 0 ≤ w) (z : ℝ) : realDensity w z = exp (-π * z ^ 2 / w ^ 2) / w := by
  rw [realDensity, ProbabilityTheory.gaussianPDFReal, coe_toNNReal _ (by positivity), mul_div_cancel₀ _ two_pi_pos.ne',
    sqrt_sq hw, inv_mul_eq_div, sub_zero]
  field_simp

variable {ι : Type} [Fintype ι] {S : Matrix ι ι ℝ} {x : ι → ℝ} {w : ℝ}

/-- The shape of `v` once `z` is known. In the paper's terms this is the Gram matrix of `QL`. -/
def narrowed (S : Matrix ι ι ℝ) (x : ι → ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  S + vecMulVec (-(w ^ 2 + quad S x)⁻¹ • S *ᵥ x) (S *ᵥ x)

theorem narrowed_mulVec (v : ι → ℝ) :
    narrowed S x w *ᵥ v = S *ᵥ v - ((S *ᵥ x) ⬝ᵥ v / (w ^ 2 + quad S x)) • S *ᵥ x := by
  rw [narrowed, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  module

private theorem mulVec_dotProduct (hS : S.PosDef) (u v : ι → ℝ) : (S *ᵥ u) ⬝ᵥ v = u ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, show Sᵀ = S from hS.1]

variable [DecidableEq ι] (hS : S.PosDef) (hw : 0 < w) (short : quad S x ≤ w ^ 2)
include hS hw

theorem det_narrowed : (narrowed S x w).det = S.det * (w ^ 2 / (w ^ 2 + quad S x)) := by
  have := quad_nonneg hS x
  have unit : IsUnit S.det := hS.det_pos.ne'.isUnit
  refine (det_add_vecMulVec S unit _ _).trans ?_
  rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec, dotProduct_smul, dotProduct_comm, ← quad,
    smul_eq_mul]
  field_simp
  ring

include short

theorem le_quad_narrowed (v : ι → ℝ) : quad S v / 2 ≤ quad (narrowed S x w) v := by
  have hx := quad_nonneg hS x
  have schwarz : (x ⬝ᵥ S *ᵥ v) ^ 2 ≤ quad S x * quad S v := by
    simpa [quad] using hS.posSemidef.norm_dotProduct_mulVec_sq_le x v
  have small : (x ⬝ᵥ S *ᵥ v) ^ 2 / (w ^ 2 + quad S x) ≤ quad S v / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right short (quad_nonneg hS v)]
  have eq : quad (narrowed S x w) v = quad S v - (x ⬝ᵥ S *ᵥ v) ^ 2 / (w ^ 2 + quad S x) := by
    rw [quad, narrowed_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_comm v (S *ᵥ x), mulVec_dotProduct hS,
      ← quad, smul_eq_mul]
    ring
  linarith

theorem posDef_narrowed : (narrowed S x w).PosDef := by
  refine posDef_of_quad_pos (fun i j => ?_) fun v hv =>
    (half_pos (quad_pos hS hv)).trans_le (le_quad_narrowed hS hw short v)
  simp only [narrowed, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    show S j i = S i j from congrFun (congrFun hS.1 i) j]
  ring

/-- The Sherman–Morrison formula. -/
theorem quad_inv_narrowed (v : ι → ℝ) : quad (narrowed S x w)⁻¹ v = quad S⁻¹ v + (v ⬝ᵥ x) ^ 2 / w ^ 2 := by
  have := quad_nonneg hS x
  have cancel : S *ᵥ S⁻¹ *ᵥ v = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hS.det_pos.ne'.isUnit, one_mulVec]
  have factor : (S *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ v + (v ⬝ᵥ x / w ^ 2) • x) / (w ^ 2 + quad S x) = v ⬝ᵥ x / w ^ 2 := by
    rw [mulVec_dotProduct hS, mulVec_add, cancel, mulVec_smul, dotProduct_add, dotProduct_smul, ← quad, smul_eq_mul,
      dotProduct_comm x v]
    field_simp
  have solves : narrowed S x w *ᵥ (S⁻¹ *ᵥ v + (v ⬝ᵥ x / w ^ 2) • x) = v := by
    rw [narrowed_mulVec, factor, mulVec_add, cancel, mulVec_smul, add_sub_cancel_right]
  have inverse := congrArg ((narrowed S x w)⁻¹ *ᵥ ·) solves
  simp only [mulVec_mulVec, nonsing_inv_mul _ (posDef_narrowed hS hw short).det_pos.ne'.isUnit, one_mulVec] at inverse
  rw [quad, ← inverse, dotProduct_add, dotProduct_smul, ← quad, smul_eq_mul]
  ring

/-- **Equation 9.3:** the joint density of `v` and `z`, factored in both ways. -/
theorem complete_square (v : ι → ℝ) (z : ℝ) : density S v * realDensity w (z - v ⬝ᵥ x) =
    realDensity √(w ^ 2 + quad S x) z * density (narrowed S x w) (v - (z / (w ^ 2 + quad S x)) • S *ᵥ x) := by
  have hx := quad_nonneg hS x
  have det : 0 < S.det := hS.det_pos
  have exponent : -π * quad S⁻¹ v + -π * (z - v ⬝ᵥ x) ^ 2 / w ^ 2 =
      -π * z ^ 2 / (w ^ 2 + quad S x) + -π * quad (narrowed S x w)⁻¹ (v - (z / (w ^ 2 + quad S x)) • S *ᵥ x) := by
    have expand (t : ℝ) : quad S⁻¹ (v - t • S *ᵥ x) = quad S⁻¹ v - 2 * t * (v ⬝ᵥ x) + t ^ 2 * quad S x := by
      simp only [quad, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        mulVec_dotProduct hS, mulVec_mulVec, nonsing_inv_mul _ det.ne'.isUnit, mul_nonsing_inv _ det.ne'.isUnit,
        one_mulVec, smul_eq_mul, dotProduct_comm x v]
      ring
    rw [quad_inv_narrowed hS hw short, expand, sub_dotProduct, smul_dotProduct, mulVec_dotProduct hS, ← quad,
      smul_eq_mul]
    field_simp
    ring
  simp only [density, weight, realDensity_eq hw.le, realDensity_eq (sqrt_nonneg _), div_mul_div_comm, ← exp_add]
  rw [sq_sqrt (by positivity), exponent, det_narrowed hS hw, sqrt_mul det.le, sqrt_div (sq_nonneg w), sqrt_sq hw.le,
    mul_left_comm, mul_div_cancel₀ _ (sqrt_pos.2 (by positivity)).ne']

end LatticeGap
