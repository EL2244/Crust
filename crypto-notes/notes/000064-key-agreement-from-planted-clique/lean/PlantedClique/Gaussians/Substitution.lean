import PlantedClique.Gaussians.Spheres

/-!
# Linear changes of Gaussian variables

Independent Gaussians stay so under any linear map with orthonormal rows. We use two cases: some coordinates, in any
orthonormal basis, are replaced by fresh ones; or a map of norm at most 1 is applied, and the noise is topped up.
-/

noncomputable section

namespace PlantedClique

open Finset Matrix MeasureTheory

variable {ι I J K : Type} [Fintype ι] [Fintype I] [Fintype J] [Fintype K]

/-! ## Arranging the coordinates -/

theorem gaussian_uncurry : gaussian (I × J) = ((gaussian J).iid I).map fun G q => G q.1 q.2 :=
  Random.ext ((Random.toMeasure_map _).trans (Measure.pi_map_uncurry stdNormal)).symm

theorem gaussianMatrix_eq_rows : gaussianMatrix I J = ((gaussian J).iid I).map fun G => .of G := by
  rw [gaussianMatrix, gaussian_uncurry, Random.map_map _]

/-- One of the matrices of an array with three indices. -/
def slice (G : ι × I × J → ℝ) (u : ι) : Matrix I J ℝ := .of fun i j => G (u, i, j)

omit [Fintype ι] [Fintype I] [Fintype J] in
@[fun_prop] theorem measurable_slice {Ω : Type} [MeasurableSpace Ω] {G : Ω → ι × I × J → ℝ} (hG : Measurable G)
    (u : ι) : Measurable fun ω => slice (G ω) u := by
  unfold slice; fun_prop

theorem gaussianMatrix_iid : (gaussianMatrix I J).iid ι = (gaussian (ι × I × J)).map fun G u => slice G u := by
  rw [gaussian_uncurry (I := ι), Random.map_map _]
  exact Random.pi_map _ fun _ => by fun_prop

/-! ## Combining two Gaussian vectors -/

/-- A linear function of two Gaussian vectors is standard if each of its marginals has the right variance. -/
theorem gaussian_combine {F : (I → ℝ) → (J → ℝ) → K → ℝ}
    (marginals : ∀ t, ∃ a b, a ⬝ᵥ a + b ⬝ᵥ b = t ⬝ᵥ t ∧ ∀ x y, t ⬝ᵥ F x y = a ⬝ᵥ x + b ⬝ᵥ y)
    (hF : Measurable fun p : (I → ℝ) × (J → ℝ) => F p.1 p.2 := by fun_prop) :
    ((gaussian I).bind fun x => (gaussian J).map (F x)) = gaussian K := by
  have joint : ((gaussian I).bind fun x => (gaussian J).map (F x))
      = ((gaussian I).prod (gaussian J)).map fun p => F p.1 p.2 := by flatten
  -- Both sides have the same characteristic function.
  refine Random.ext (Measure.ext_of_integral_cos fun t c => ?_)
  obtain ⟨a, b, variance, marginal⟩ := marginals t
  rw [joint, Random.toMeasure_map _ hF, integral_map hF.aemeasurable (by fun_prop), Random.toMeasure_prod]
  simp only [marginal, toMeasure_gaussian, integral_cos_stdGaussian_prod, integral_cos_stdGaussian, variance]

/-- Let `write` be an isometry, with transpose `read`. Then the coordinates `read G` can be replaced by fresh ones. -/
theorem gaussian_replace {read : (I → ℝ) → J → ℝ} {write : (J → ℝ) → I → ℝ}
    (adjoint : ∀ G z, G ⬝ᵥ write z = read G ⬝ᵥ z) (inverse : ∀ z, read (write z) = z)
    (hr : Measurable read := by fun_prop) (hw : Measurable write := by fun_prop) :
    ((gaussian J).bind fun z => (gaussian I).map fun G => G + write (z - read G)) = gaussian I := by
  have adjoint' (z G) : write z ⬝ᵥ G = z ⬝ᵥ read G := by rw [dotProduct_comm, adjoint, dotProduct_comm]
  refine gaussian_combine fun t => ⟨read t, t - write (read t), ?_, fun z G => ?_⟩
  · simp only [dotProduct_sub, sub_dotProduct]
    simp only [adjoint', inverse]
    rw [adjoint]
    ring
  · simp only [dotProduct_add, dotProduct_sub, sub_dotProduct, adjoint, adjoint']
    ring

/-- Multiply a Gaussian vector by `A`, and add the noise that is then missing. -/
theorem gaussian_top_up [DecidableEq K] {A : Matrix K I ℝ} {B : Matrix K J ℝ} (complete : A * Aᵀ + B * Bᵀ = 1) :
    ((gaussian I).bind fun x => (gaussian J).map fun y => A *ᵥ x + B *ᵥ y) = gaussian K := by
  refine gaussian_combine fun t => ⟨t ᵥ* A, t ᵥ* B, ?_, fun x y => by simp only [dotProduct_add, dotProduct_mulVec]⟩
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← dotProduct_add, ← add_mulVec, complete, one_mulVec]

/-- Multiply a Gaussian matrix by `Aᵀ`, and add the noise that is then missing. -/
theorem gaussianMatrix_top_up [DecidableEq K] {A : Matrix K I ℝ} {B : Matrix K J ℝ} (complete : A * Aᵀ + B * Bᵀ = 1) :
    ((gaussianMatrix ι I).bind fun G => (gaussianMatrix ι J).map fun G' => G * Aᵀ + G' * Bᵀ) = gaussianMatrix ι K := by
  -- The rows are independent, so they can be treated one at a time.
  simp only [gaussianMatrix_eq_rows, ← gaussian_top_up complete, Random.iid]
  simp (disch := fun_prop) only [Random.pi_bind, Random.pi_map]
  flatten
  refine Random.bind_congr _ fun G => Random.bind_congr _ fun G' => congrArg _ (Matrix.ext fun i l => ?_)
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

end PlantedClique
