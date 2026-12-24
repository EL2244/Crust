import Shared.Probability.Gaussian.Vector

/-!
# Linear images of Gaussian vectors

A law on `ℝⁿ` is determined by its Fourier transform. So the law of `A x`, for a standard Gaussian `x`, depends only on
the covariance `A Aᵀ`. Rotation invariance and the independence of uncorrelated Gaussians follow.
-/

noncomputable section

open Set Filter Topology MeasureTheory Real Matrix
open ProbabilityTheory (gaussianReal)

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

/-! ## Uniqueness of the Fourier transform -/

namespace MeasureTheory.Measure

/-- `Measure.ext_of_charFunDual`, with real integrals. -/
theorem ext_of_integral_cos_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∫ x, cos (L x + c) ∂μ = ∫ x, cos (L x + c) ∂ν) : μ = ν := by
  refine ext_of_charFunDual (funext fun L => ?_)
  have parts (ρ : Measure E) [IsFiniteMeasure ρ] : charFunDual ρ L =
      (∫ x, cos (L.toLinearMap x + 0) ∂ρ : ℝ) + (∫ x, cos (L.toLinearMap x + -(π / 2)) ∂ρ : ℝ) * Complex.I := by
    have int : Integrable (fun x => Complex.exp (L x * Complex.I)) ρ :=
      .of_bound (by fun_prop) 1 (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFunDual_apply, ← integral_re_add_im int]
    simp [← sub_eq_add_neg, cos_sub_pi_div_two]
  rw [parts, parts, h, h]

private theorem exists_dotProduct (L : (ι → ℝ) →ₗ[ℝ] ℝ) : ∃ t : ι → ℝ, ∀ x, L x = t ⬝ᵥ x := by
  classical
  exact ⟨fun i => L fun j => if i = j then 1 else 0, fun x => (L.pi_apply_eq_sum_univ x).trans (dotProduct_comm x _)⟩

/-- A law on `ℝⁿ` is determined by its Fourier transform. -/
theorem ext_of_integral_cos {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (t : ι → ℝ) (c : ℝ), ∫ x, cos (t ⬝ᵥ x + c) ∂μ = ∫ x, cos (t ⬝ᵥ x + c) ∂ν) : μ = ν :=
  ext_of_integral_cos_dual fun L c => (exists_dotProduct L).elim fun t ht => by simp only [ht, h]

/-- The same for the joint law of two vectors. -/
theorem ext_of_integral_cos_prod {μ ν : Measure ((ι → ℝ) × (κ → ℝ))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (s : ι → ℝ) (t : κ → ℝ) (c : ℝ), ∫ p, cos (s ⬝ᵥ p.1 + t ⬝ᵥ p.2 + c) ∂μ = ∫ p, cos (s ⬝ᵥ p.1 + t ⬝ᵥ p.2 + c) ∂ν) :
    μ = ν := by
  refine ext_of_integral_cos_dual fun L c => ?_
  obtain ⟨s, hs⟩ := exists_dotProduct (L ∘ₗ .inl ℝ _ _)
  obtain ⟨t, ht⟩ := exists_dotProduct (L ∘ₗ .inr ℝ _ _)
  rw [← L.coprod_comp_inl_inr]
  simp only [LinearMap.coprod_apply, hs, ht, h]

/-- The same on the line. -/
theorem ext_of_integral_cos_real {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t c : ℝ, ∫ x, cos (t * x + c) ∂μ = ∫ x, cos (t * x + c) ∂ν) : μ = ν := by
  refine ext_of_integral_cos_dual fun L c => ?_
  obtain ⟨t, ht⟩ : ∃ t, ∀ x, L x = t * x := ⟨L 1, fun x => by rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]⟩
  simp only [ht, h]

end MeasureTheory.Measure

/-! ## Linear images -/

theorem integral_cos_stdGaussian_prod (a : ι → ℝ) (b : κ → ℝ) (c : ℝ) :
    ∫ p, cos (a ⬝ᵥ p.1 + b ⬝ᵥ p.2 + c) ∂(stdGaussian ι).prod (stdGaussian κ) = exp (-(a ⬝ᵥ a + b ⬝ᵥ b) / 2) * cos c := by
  have e (x : ι → ℝ) (y : κ → ℝ) : a ⬝ᵥ x + b ⬝ᵥ y + c = b ⬝ᵥ y + (a ⬝ᵥ x + c) := by ring
  rw [integral_prod _ (by integrable_by_growth)]
  simp only [e, integral_cos_stdGaussian, integral_const_mul, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- A linear form in a standard Gaussian vector is Gaussian. -/
theorem stdGaussian_map_dotProduct (a : ι → ℝ) : (stdGaussian ι).map (fun x => a ⬝ᵥ x) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  refine Measure.ext_of_integral_cos_real fun t c => ?_
  have h := integral_cos_stdGaussian (t • a) c
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rw [gaussianReal_toNNReal, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), h]
  simp only [zero_add, ← mul_assoc, integral_cos_stdNormal, mul_pow,
    sq_sqrt (show 0 ≤ a ⬝ᵥ a from Finset.sum_nonneg fun _ _ => mul_self_nonneg _), sq t]

theorem stdGaussian_abs_dotProduct_ge_le {a : ι → ℝ} {σ t : ℝ} (hσ : 0 < σ) (ha : a ⬝ᵥ a ≤ σ ^ 2) (ht : 0 ≤ t) :
    (stdGaussian ι).real {x | t * σ ≤ |a ⬝ᵥ x|} ≤ exp (-t ^ 2 / 2) := by
  have tail : MeasurableSet {y : ℝ | t * σ ≤ |y|} := by measurable_set
  refine (map_measureReal_apply (f := fun x => a ⬝ᵥ x) (by fun_prop) tail).ge.trans (le_trans ?_ (stdNormal_abs_ge_le ht))
  rw [stdGaussian_map_dotProduct, gaussianReal_toNNReal, map_measureReal_apply (by fun_prop) tail]
  refine measureReal_mono fun z (hz : t * σ ≤ |0 + √(a ⬝ᵥ a) * z|) => le_of_mul_le_mul_right (hz.trans ?_) hσ
  rw [zero_add, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨hσ.le, ha⟩) (abs_nonneg z)

instance isProbabilityMeasure_stdGaussian_map_mulVec (A : Matrix κ ι ℝ) :
    IsProbabilityMeasure ((stdGaussian ι).map fun x => A *ᵥ x) := inferInstance

private theorem vecMul_dot (s : κ → ℝ) (t : η → ℝ) (A : Matrix κ ι ℝ) (B : Matrix η ι ℝ) :
    (s ᵥ* A) ⬝ᵥ (t ᵥ* B) = s ⬝ᵥ (A * Bᵀ) *ᵥ t := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem integral_cos_stdGaussian_map_mulVec (A : Matrix κ ι ℝ) (t : κ → ℝ) (c : ℝ) :
    ∫ y, cos (t ⬝ᵥ y + c) ∂((stdGaussian ι).map fun x => A *ᵥ x) = exp (-(t ⬝ᵥ (A * Aᵀ) *ᵥ t) / 2) * cos c := by
  rw [integral_map (by fun_prop) (by fun_prop), ← vecMul_dot]
  simp only [dotProduct_mulVec, integral_cos_stdGaussian]

/-- A centered Gaussian vector is determined by its covariance. -/
theorem stdGaussian_map_mulVec_congr {A : Matrix η ι ℝ} {B : Matrix η κ ℝ} (h : A * Aᵀ = B * Bᵀ) :
    (stdGaussian ι).map (fun x => A *ᵥ x) = (stdGaussian κ).map fun x => B *ᵥ x :=
  Measure.ext_of_integral_cos fun t c => by simp only [integral_cos_stdGaussian_map_mulVec, h]

/-- Rotation invariance: a matrix with orthonormal rows takes a standard Gaussian to a standard Gaussian. -/
theorem stdGaussian_map_mulVec [DecidableEq κ] {A : Matrix κ ι ℝ} (h : A * Aᵀ = 1) :
    (stdGaussian ι).map (fun x => A *ᵥ x) = stdGaussian κ := by
  have e : A * Aᵀ = (1 : Matrix κ κ ℝ) * (1 : Matrix κ κ ℝ)ᵀ := by rw [h, transpose_one, Matrix.mul_one]
  rw [stdGaussian_map_mulVec_congr e]
  simp only [one_mulVec, Measure.map_id']

/-- Uncorrelated Gaussian vectors are independent. -/
theorem stdGaussian_map_mulVec_prod {A : Matrix κ ι ℝ} {B : Matrix η ι ℝ} (h : A * Bᵀ = 0) :
    (stdGaussian ι).map (fun x => (A *ᵥ x, B *ᵥ x)) =
      ((stdGaussian ι).map fun x => A *ᵥ x).prod ((stdGaussian ι).map fun x => B *ᵥ x) := by
  refine Measure.ext_of_integral_cos_prod fun s t c => ?_
  have orthogonal : (s ᵥ* A) ⬝ᵥ (t ᵥ* B) = 0 := by simp [vecMul_dot, h]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.map_fst, Prod.map_snd, dotProduct_mulVec, integral_cos_stdGaussian_prod, ← add_dotProduct, integral_cos_stdGaussian]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (t ᵥ* B) (s ᵥ* A), orthogonal, add_zero, zero_add]

/-- Rotating a pair of independent standard Gaussian vectors gives another such pair. -/
theorem stdGaussian_prod_map_rotate {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian ι).prod (stdGaussian ι)).map (fun p => (a • p.1 + b • p.2, b • p.1 - a • p.2)) =
      (stdGaussian ι).prod (stdGaussian ι) := by
  refine Measure.ext_of_integral_cos_prod fun s t c => ?_
  have e (x y : ι → ℝ) : s ⬝ᵥ (a • x + b • y) + t ⬝ᵥ (b • x - a • y) = (a • s + b • t) ⬝ᵥ x + (b • s - a • t) ⬝ᵥ y := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have length : (a • s + b • t) ⬝ᵥ (a • s + b • t) + (b • s - a • t) ⬝ᵥ (b • s - a • t) = s ⬝ᵥ s + t ⬝ᵥ t := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (s ⬝ᵥ s + t ⬝ᵥ t) * h
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_cos_stdGaussian_prod, integral_cos_stdGaussian_prod, length]

theorem stdGaussian_prod_map_mix {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian ι).prod (stdGaussian ι)).map (fun p => a • p.1 + b • p.2) = stdGaussian ι := by
  have e := congrArg (Measure.map Prod.fst) (stdGaussian_prod_map_rotate (ι := ι) h)
  rwa [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_map measurable_fst (by fun_prop)] at e

/-! ## The sphere -/

instance isProbabilityMeasure_uniformSphere : IsProbabilityMeasure (uniformSphere ι) := by
  unfold uniformSphere; infer_instance

/-- `uniformSphere` lives on the Euclidean unit sphere. -/
theorem uniformSphere_ae_unit [Nonempty ι] : ∀ᵐ x ∂uniformSphere ι, ∑ i, x i ^ 2 = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have null := stdNormal_singleton 0
  rw [← stdGaussian_map_eval i, Measure.map_apply (by fun_prop) isClosed_singleton.measurableSet] at null
  rw [ae_iff, uniformSphere, Measure.map_apply (by fun_prop) (by measurable_set)]
  refine measure_mono_null (fun x hx => by_contra fun (ne : x i ≠ 0) => hx ?_) null
  have pos : 0 < ∑ j, x j ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  simp only [div_pow, sq_sqrt pos.le, ← Finset.sum_div, div_self pos.ne']

/-- `uniformSphere` is invariant under rotations. -/
theorem uniformSphere_map_mulVec [DecidableEq ι] {A : Matrix ι ι ℝ} (h : A * Aᵀ = 1) :
    (uniformSphere ι).map (fun x => A *ᵥ x) = uniformSphere ι := by
  unfold uniformSphere
  conv_rhs => rw [← stdGaussian_map_mulVec h]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (stdGaussian ι).map (funext fun x => funext fun i => ?_)
  have length : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
    rw [← vecMul_transpose, vecMul_dot, transpose_transpose, mul_eq_one_comm.1 h, one_mulVec]
  simp only [dotProduct, ← sq] at length
  simp only [Function.comp_apply, length]
  simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
