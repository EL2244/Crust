import Shared.Probability.Gaussian.Linear
import Shared.Probability.Measure.Distance

/-! # The distance between a Gaussian and its shift -/

noncomputable section

open Set MeasureTheory Real
open ProbabilityTheory (gaussianReal)

variable {ι : Type*} [Fintype ι]

/-- The best test between a standard Gaussian and its shift by `m` is the hyperplane halfway between the means. -/
theorem statDist_stdGaussian_shift (m : ι → ℝ) :
    ((stdGaussian ι).map fun z => m + z).statDist (stdGaussian ι) = normalCDF (√(m ⬝ᵥ m) / 2) - normalCDF (-(√(m ⬝ᵥ m) / 2)) := by
  have square := sq_sqrt (show 0 ≤ m ⬝ᵥ m from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rcases (sqrt_nonneg (m ⬝ᵥ m)).eq_or_lt with zero | pos
  · obtain rfl : m = 0 := dotProduct_self_eq_zero.1 (by rw [← square, ← zero]; simp)
    simp
  have half (c : ℝ) : (stdGaussian ι).real {x | √(m ⬝ᵥ m) * c ≤ m ⬝ᵥ x} = 1 - normalCDF c := by
    refine (map_measureReal_apply (f := fun x => m ⬝ᵥ x) (by fun_prop) measurableSet_Ici).symm.trans ?_
    rw [stdGaussian_map_dotProduct, gaussianReal_toNNReal, map_measureReal_apply (by fun_prop) measurableSet_Ici, ← stdNormal_real_Ici]
    exact congrArg _ (Set.ext fun z => by simp only [mem_preimage, mem_Ici, zero_add, mul_le_mul_iff_of_pos_left pos])
  rw [(Measure.statDist_eq_of_density (by fun_prop) (fun _ => (exp_pos _).le) (stdGaussian_map_add m)).1,
    map_measureReal_apply (by fun_prop) (by measurable_set), ← sub_sub_sub_cancel_left (normalCDF _) (normalCDF _) 1, ← half, ← half]
  congr 2 <;> ext x <;> simp only [mem_preimage, mem_ofPred_eq, one_le_exp_iff, dotProduct_add] <;>
    constructor <;> intro <;> linarith

theorem statDist_stdGaussian_shift_le (m : ι → ℝ) :
    ((stdGaussian ι).map fun z => m + z).statDist (stdGaussian ι) ≤ √(m ⬝ᵥ m) / √(2 * π) := by
  rw [statDist_stdGaussian_shift]
  exact (le_abs_self _).trans ((abs_normalCDF_sub_le _ _).trans_eq (by rw [sub_neg_eq_add, add_halves, abs_of_nonneg (sqrt_nonneg _)]))

/-- Two spherical Gaussians of the same width. -/
theorem statDist_stdGaussian_affine_le (m n : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ((stdGaussian ι).map fun z => m + σ • z).statDist ((stdGaussian ι).map fun z => n + σ • z) ≤
      √((m - n) ⬝ᵥ (m - n)) / (σ * √(2 * π)) := by
  have h := (Measure.statDist_map_le (f := fun z => n + σ • z) (by fun_prop)).trans (statDist_stdGaussian_shift_le (σ⁻¹ • (m - n)))
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  simp only [Function.comp_def, smul_add, smul_inv_smul₀ hσ.ne', ← add_assoc, add_sub_cancel] at h
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sqrt_mul (mul_self_nonneg _),
    sqrt_mul_self (inv_pos.2 hσ).le] at h
  exact h.trans_eq (by ring)

theorem statDist_gaussianReal_le (m n : ℝ) {v : NNReal} (hv : 0 < v) :
    (gaussianReal m v).statDist (gaussianReal n v) ≤ |m - n| / (√v * √(2 * π)) := by
  have e (c : ℝ) : gaussianReal c v = ((stdGaussian Unit).map fun z => (fun _ => c) + √v • z).map fun x => x () := by
    conv_lhs => rw [← toNNReal_coe (r := v)]
    rw [gaussianReal_toNNReal, ← stdGaussian_map_eval (), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [e m, e n]
  refine ((Measure.statDist_map_le (by fun_prop)).trans (statDist_stdGaussian_affine_le _ _ (sqrt_pos.2 (NNReal.coe_pos.2 hv)))).trans_eq ?_
  simp only [dotProduct, Fintype.sum_unique, Pi.sub_apply, sqrt_mul_self_eq_abs]
