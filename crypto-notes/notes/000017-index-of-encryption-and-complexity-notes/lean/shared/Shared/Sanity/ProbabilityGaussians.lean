import Shared.Probability.Gaussian.Linear
import Shared.Probability.Gaussian.Modular
import Shared.Probability.Measure.Comparison
import Shared.Probability.Measure.PMF

/-!
# Gaussians

Tests of `gaussianWeight`, the discrete, truncated and rounded Gaussians, `lawMod` and `uniformSphere`. They show that the
width is the standard deviation of Mathlib's Gaussian, relate it to Regev's parameter, give the values at degenerate
widths and moduli, and characterize the uniform law on the sphere.
-/

noncomputable section

namespace Shared.Sanity.ProbabilityGaussians

open MeasureTheory Real

variable {ι : Type*}

/-! ## Gaussians on the integers and modulo `q` -/

/-- The width is the standard deviation of the real Gaussian that has this density. -/
theorem gaussianWeight_eq_pdf {σ : ℝ} (pos : 0 < σ) (x : ℝ) :
    gaussianWeight σ x = σ * √(2 * π) * ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal x := by
  have : √(2 * π) ≠ 0 := by positivity
  rw [gaussianWeight, ProbabilityTheory.gaussianPDFReal, coe_toNNReal _ (sq_nonneg σ),
    sqrt_mul (x := 2 * π) (by positivity), sqrt_sq pos.le, sub_zero]
  field_simp

/-- Regev's `ρ_s(x) = exp (-π x² / s²)` has the width `s / √(2π)`. -/
theorem gaussianWeight_regev (s x : ℝ) : gaussianWeight (s / √(2 * π)) x = exp (-π * x ^ 2 / s ^ 2) := by
  rw [gaussianWeight, div_pow, sq_sqrt (by positivity)]
  congr 1
  by_cases h : s = 0
  · simp [h]
  · field_simp

/-- The truncated Gaussian has the probabilities of the discrete Gaussian, given that the sample lies in the range. -/
theorem mass_truncatedGaussian {σ : ℝ} (pos : 0 < σ) (B : ℕ) (x : ℤ) :
    (truncatedGaussian σ B).mass x = if |x| ≤ B then
      discreteGaussianMass σ x / ∑ k ∈ Finset.Icc (-B : ℤ) B, discreteGaussianMass σ k else 0 := by
  have := (zero_lt_one.trans_le (one_le_tsum_gaussianWeight pos)).ne'
  rw [Law.mass_def, Law.pr_eq, ex_truncatedGaussian]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_Icc, abs_le, discreteGaussianMass,
    ← Finset.sum_div, div_div_div_cancel_right₀ this, ite_div, zero_div]

/-- Reducing modulo `q` is Mathlib's image of a mass function on the integers. -/
theorem toPMF_lawMod {q : ℕ} (hq : 0 < q) (p : PMF ℤ) :
    (lawMod q fun x => (p x).toReal).toPMF = p.map Int.cast := by
  classical
  have total : ∑' x, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  refine PMF.ext fun a => ?_
  rw [Law.toPMF_apply, Law.mass, Law.pr_eq, lawMod_ex hq (fun _ => ENNReal.toReal_nonneg) (by rw [total]; norm_num), total,
    div_one, ← ENNReal.ofReal_toReal ((p.map Int.cast).apply_ne_top a), PMF.map_apply,
    ENNReal.tsum_toReal_eq fun x => by split_ifs <;> simp [p.apply_ne_top]]
  exact congrArg _ (tsum_congr fun x => by by_cases h : (x : ZMod q) = a <;> simp [h, @eq_comm _ a])

/-- For an integer random variable on a probability space, `lawMod` is the law of its residue. -/
theorem ex_lawMod_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℤ}
    (hX : Measurable X) {q : ℕ} [NeZero q] (φ : ZMod q → ℝ) :
    (lawMod q fun x => μ.real {ω | X ω = x}).ex φ = ∫ ω, φ (X ω) ∂μ := by
  obtain ⟨C, bound⟩ := (Set.finite_range fun a => |φ a|).bddAbove
  have total := hasSum_measureReal_mul (μ := μ) hX (φ := fun _ => 1) (C := 1) (by simp)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at total
  exact (hasSum_lawMod (NeZero.pos q) (fun _ => measureReal_nonneg) total φ).unique
    (hasSum_measureReal_mul hX (φ := fun x => φ x) fun x => bound ⟨_, rfl⟩)

/-- If the sum of the weights is zero or diverges, `lawMod` is the point 0. -/
theorem lawMod_of_tsum_eq_zero (q : ℕ) {p : ℤ → ℝ} (h : ∑' x, p x = 0) : lawMod q p = .pure 0 := by
  simp [lawMod, h]

/-- At a positive width every residue is possible. -/
theorem mass_discreteGaussianMod_pos {q : ℕ} [NeZero q] {σ : ℝ} (pos : 0 < σ) (a : ZMod q) :
    0 < (discreteGaussianMod q σ).mass a := by
  have sum := hasSum_discreteGaussianMod (NeZero.pos q) pos fun x => if x = a then 1 else 0
  rw [Law.mass_def, Law.pr_eq]
  refine lt_of_lt_of_le ?_ (le_hasSum sum (a.val : ℤ) fun x _ =>
    mul_nonneg (discreteGaussianMass_pos pos x).le (by split_ifs <;> norm_num))
  simpa using discreteGaussianMass_pos pos _

/-- The rounded Gaussian rounds a sample of Mathlib's Gaussian with variance `σ²`. -/
theorem roundedGaussianMass_eq_gaussianReal (σ : ℝ) (x : ℤ) :
    roundedGaussianMass σ x = (ProbabilityTheory.gaussianReal 0 (σ ^ 2).toNNReal).real {z | round z = x} := by
  rw [← stdNormal_map_eq_gaussianReal, map_measureReal_apply (by fun_prop) (by measurable_set)]
  simp [roundedGaussianMass]

/-- A negative width counts as its absolute value. -/
theorem discreteGaussianMod_neg (q : ℕ) (σ : ℝ) : discreteGaussianMod q (-σ) = discreteGaussianMod q σ := by
  unfold discreteGaussianMod discreteGaussianMass gaussianWeight
  simp only [neg_sq]

/-- At width 0 and at modulus 0 `discreteGaussianMod` is the point 0. The truncated Gaussian of width 0 is uniform on
its range. -/
theorem gaussians_at_zero (q B : ℕ) (σ : ℝ) :
    discreteGaussianMod q 0 = Law.pure 0 ∧ discreteGaussianMod 0 σ = Law.pure 0 ∧
      truncatedGaussian 0 B = unifOn (Finset.Icc (-B : ℤ) B) ⟨0, by simp⟩ := by
  refine ⟨?_, by simp [discreteGaussianMod, lawMod], Law.ext' fun φ => ?_⟩
  · have : discreteGaussianMass 0 = fun _ => 0 := funext fun x => by
      simp [discreteGaussianMass, gaussianWeight, tsum_const]
    simp [discreteGaussianMod, lawMod, this]
  · refine (ex_truncatedGaussian 0 B φ).trans (.trans ?_ (ex_unifOn _ _ φ).symm)
    simp [gaussianWeight]

/-! ## The sphere -/

/-- In dimension one, a uniform unit vector is 1 with probability 1/2. -/
theorem uniformSphere_one : (uniformSphere Unit).real {x | x () = 1} = 1 / 2 := by
  have measurable : Measurable fun (x : Unit → ℝ) (i : Unit) => x i / √(∑ j, x j ^ 2) := by fun_prop
  have event : MeasurableSet {x : Unit → ℝ | x () = 1} := (measurable_pi_apply ()) (measurableSet_singleton 1)
  rw [uniformSphere, map_measureReal_apply measurable event]
  have : (fun (x : Unit → ℝ) (i : Unit) => x i / √(∑ j, x j ^ 2)) ⁻¹' {x | x () = 1} =
      (fun x => x ()) ⁻¹' Set.Ioi 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq_eq_abs,
      Set.mem_Ioi]
    rcases lt_trichotomy (x ()) 0 with h | h | h
    · rw [abs_of_neg h, div_neg, div_self h.ne]
      norm_num [h.le]
    · simp [h]
    · simp [abs_of_pos h, h, h.ne']
  rw [this, ← map_measureReal_apply (measurable_pi_apply ()) measurableSet_Ioi, stdGaussian_map_eval, stdNormal_real_Ioi,
    normalCDF_zero]
  norm_num

/-- Each coordinate of a uniform unit vector has the mean square `1 / n`. -/
theorem integral_sq_uniformSphere [Fintype ι] (i : ι) : ∫ x, x i ^ 2 ∂uniformSphere ι = 1 / Fintype.card ι := by
  classical
  have : Nonempty ι := ⟨i⟩
  have integrable (j : ι) : Integrable (fun x => x j ^ 2) (uniformSphere ι) :=
    (integrable_const 1).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (uniformSphere_ae_unit.mono fun x h => by
      rw [norm_of_nonneg (sq_nonneg _), ← h]
      exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have same (j : ι) : ∫ x, x j ^ 2 ∂uniformSphere ι = ∫ x, x i ^ 2 ∂uniformSphere ι := by
    have orthogonal : (Equiv.swap i j).permMatrix ℝ * ((Equiv.swap i j).permMatrix ℝ).transpose = 1 := by
      rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    conv_rhs => rw [← uniformSphere_map_mulVec orthogonal,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    simp [Matrix.permMatrix_mulVec]
  have total : ∑ j, ∫ x, x j ^ 2 ∂uniformSphere ι = 1 := by
    rw [← integral_finsetSum _ fun j _ => integrable j, integral_congr_ae uniformSphere_ae_unit]
    simp
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← total]
  simp [same, mul_comm]

open Matrix in
/-- For two vectors of the same length, some orthogonal matrix carries the first to the second. -/
theorem exists_orthogonal_vecMul [Fintype ι] [DecidableEq ι] {s t : ι → ℝ} (h : s ⬝ᵥ s = t ⬝ᵥ t) :
    ∃ A : Matrix ι ι ℝ, A * Aᵀ = 1 ∧ s ᵥ* A = t := by
  by_cases e : s = t
  · exact ⟨1, by simp, by simp [e]⟩
  set v := s - t with hv
  have ne : v ⬝ᵥ v ≠ 0 := fun zero => e (sub_eq_zero.1 (dotProduct_self_eq_zero.1 zero))
  have twice : v ⬝ᵥ v = 2 * (s ⬝ᵥ v) := by
    simp only [hv, sub_dotProduct, dotProduct_sub, dotProduct_comm t s, h]
    ring
  refine ⟨1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v, ?_, ?_⟩
  · simp only [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      vecMulVec_smul, smul_sub, smul_smul]
    rw [show 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v) * (v ⬝ᵥ v)) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) by field_simp; ring, add_smul]
    abel
  · rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_smul,
      show 2 / (v ⬝ᵥ v) * (s ⬝ᵥ v) = 1 by rw [div_mul_eq_mul_div, ← twice, div_self ne], one_smul, hv, sub_sub_cancel]

open Matrix in
/-- A probability measure on the unit sphere that is invariant under orthogonal maps is `uniformSphere`. That
`uniformSphere` has these properties is `uniformSphere_ae_unit` and `uniformSphere_map_mulVec`. -/
theorem eq_uniformSphere [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (unit : ∀ᵐ x ∂ν, ∑ i, x i ^ 2 = 1) (invariant : ∀ A : Matrix ι ι ℝ, A * Aᵀ = 1 → ν.map (A *ᵥ ·) = ν) :
    ν = uniformSphere ι := by
  refine Measure.ext_of_integral_cos fun t c => ?_
  have radial {ρ : Measure (ι → ℝ)} (invariant : ∀ A : Matrix ι ι ℝ, A * Aᵀ = 1 → ρ.map (A *ᵥ ·) = ρ) {u : ι → ℝ}
      (unit : ∑ i, u i ^ 2 = 1) : ∫ x, cos (√(t ⬝ᵥ t) * (u ⬝ᵥ x) + c) ∂ρ = ∫ x, cos (t ⬝ᵥ x + c) ∂ρ := by
    have length : t ⬝ᵥ t = (√(t ⬝ᵥ t) • u) ⬝ᵥ (√(t ⬝ᵥ t) • u) := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul,
        mul_self_sqrt (x := t ⬝ᵥ t) (Finset.sum_nonneg fun i _ => mul_self_nonneg _),
        show u ⬝ᵥ u = 1 by simpa only [dotProduct, sq] using unit, smul_eq_mul, mul_one]
    obtain ⟨A, orthogonal, carries⟩ := exists_orthogonal_vecMul length
    conv_rhs => rw [← invariant A orthogonal,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [dotProduct_mulVec, carries, smul_dotProduct, smul_eq_mul]
  have swap := integral_integral_swap (μ := uniformSphere ι) (ν := ν)
    (f := fun u x => cos (√(t ⬝ᵥ t) * (u ⬝ᵥ x) + c))
    ((integrable_const 1).mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (.of_forall fun _ => abs_cos_le_one _))
  have left := integral_congr_ae (μ := uniformSphere ι) (uniformSphere_ae_unit.mono fun u => radial invariant)
  have right := integral_congr_ae (μ := ν) (unit.mono fun x => radial fun A => uniformSphere_map_mulVec)
  simp only [integral_const, probReal_univ, one_smul] at left right
  rw [← left, ← right, swap]
  simp only [dotProduct_comm]

end Shared.Sanity.ProbabilityGaussians
