import PlantedClique.Protocol.Edge
import PlantedClique.Signs.Noise

/-!
# The reflection turns noise into noise

The matrix W is a linear function of the speaker's vector `x` and of the noise `G`, and this function has orthonormal
rows. So has the function that gives A W + A′ G₂, the message of a round before it is turned into signs. This is the
calculation of covariances in the proof of Lemma 9.4.

To write these functions as matrices, we read `G` and W as vectors whose entries are numbered by pairs. Multiplying them
by a matrix, on either side, then becomes a Kronecker product.
-/

noncomputable section

namespace PlantedClique

open Finset Matrix
open scoped Kronecker

variable {I J J' : Type} [Fintype J']

/-! ## The factor α and the bias -/

theorem gain_pos (ω : J' → ℝ) : 0 < gain ω := by rw [gain, dotProduct_self_eq_l2Norm_sq]; positivity

theorem gain_mul (ω : J' → ℝ) : gain ω * (1 + ω ⬝ᵥ ω) = 2 :=
  div_mul_cancel₀ _ (by rw [dotProduct_self_eq_l2Norm_sq]; positivity)

theorem abs_gain_le (ω : J' → ℝ) : |gain ω| ≤ 2 := by
  rw [abs_of_pos (gain_pos ω), gain, dotProduct_self_eq_l2Norm_sq]
  exact div_le_self zero_le_two (le_add_of_nonneg_right (sq_nonneg _))

theorem l2Norm_gain_smul_le (ω : J' → ℝ) : l2Norm (gain ω • ω) ≤ 1 := by
  rw [l2Norm_real_smul, abs_of_pos (gain_pos ω)]
  linarith [dotProduct_self_eq_l2Norm_sq ω ▸ gain_mul ω, mul_nonneg (gain_pos ω).le (sq_nonneg (l2Norm ω - 1))]

/-- The map from `x` to α ω (A x)ᵀ, which is the mean of the message of a round before it is turned into signs. -/
def bias (A : Matrix J I ℝ) (ω : J' → ℝ) : Matrix (J' × J) I ℝ := .of fun q i => gain ω * ω q.1 * A q.2 i

variable [Fintype I]

theorem bias_mulVec (A : Matrix J I ℝ) (ω : J' → ℝ) (x : I → ℝ) : bias A ω *ᵥ x = outer (gain ω • ω) (A *ᵥ x) :=
  funext fun q => by simp [bias, outer, mulVec, dotProduct, mul_sum, mul_assoc]

/-! ## The matrix W -/

section

variable [DecidableEq I] [DecidableEq J']

/-- The map from `x` to its part of W, which is α x ωᵀ. -/
def reflectVector (I : Type) [DecidableEq I] (ω : J' → ℝ) : Matrix (I × J') I ℝ :=
  .of fun q i => if q.1 = i then gain ω * ω q.2 else 0

/-- The map from `G` to its part of W, which is G (1 - α ω ωᵀ). -/
def reflectNoise (I : Type) [DecidableEq I] (ω : J' → ℝ) : Matrix (I × J') (I × J') ℝ :=
  1 ⊗ₖ (1 - gain ω • vecMulVec ω ω)

theorem reflect_eq (G : I × J' → ℝ) (x : I → ℝ) (ω : J' → ℝ) :
    reflect (mat G) x ω = mat (reflectVector I ω *ᵥ x + reflectNoise I ω *ᵥ G) := by
  have vector : mat (reflectVector I ω *ᵥ x) = gain ω • vecMulVec x ω := by
    ext i l
    simp [mat, reflectVector, mulVec, dotProduct, vecMulVec_apply, mul_assoc, mul_comm (x _)]
  have noise (M : Matrix J' J' ℝ) : mat (1 ⊗ₖ M *ᵥ G) = (M * (mat G)ᵀ)ᵀ :=
    congrArg mat (vec_mul_eq_mulVec M (mat G)ᵀ).symm
  rw [mat_add, vector, reflectNoise, noise, reflect, sub_vecMulVec, smul_sub]
  simp [Matrix.mul_sub, mul_vecMulVec, add_sub_left_comm]

/-- One row of W has the covariance α² ω ωᵀ + (1 - α ω ωᵀ)², which is the identity. -/
private theorem row_covariance (ω : J' → ℝ) :
    gain ω ^ 2 • vecMulVec ω ω + (1 - gain ω • vecMulVec ω ω) * (1 - gain ω • vecMulVec ω ω)ᵀ = 1 := by
  simp only [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, mul_sub, sub_mul, mul_one, one_mul,
    smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  linear_combination (norm := module) (gain ω * gain_mul ω) • vecMulVec ω ω

/-- So the map from `x` and `G` to W has orthonormal rows. -/
theorem reflect_orthonormal (ω : J' → ℝ) :
    reflectVector I ω * (reflectVector I ω)ᵀ + reflectNoise I ω * (reflectNoise I ω)ᵀ = 1 := by
  have vector : reflectVector I ω * (reflectVector I ω)ᵀ = 1 ⊗ₖ (gain ω ^ 2 • vecMulVec ω ω) := by
    ext ⟨i, l⟩ ⟨i', l'⟩
    by_cases same : i = i' <;> simp [reflectVector, Matrix.mul_apply, vecMulVec_apply, same, sq, mul_mul_mul_comm]
  rw [vector, reflectNoise, ← kroneckerMap_transpose, ← mul_kronecker_mul, transpose_one, Matrix.one_mul,
    ← kronecker_add, row_covariance, one_kronecker_one]

end

/-! ## The matrix A W + A′ G₂ -/

variable [DecidableEq J']

/-- The map from a matrix W to (A W)ᵀ. Read as a vector, this is Mathlib's `vec (A * W)`. -/
private def through (J' : Type) [DecidableEq J'] (A : Matrix J I ℝ) : Matrix (J' × J) (I × J') ℝ :=
  (1 ⊗ₖ A).submatrix id (Equiv.prodComm I J')

private theorem through_mulVec (A : Matrix J I ℝ) (W : I × J' → ℝ) : through J' A *ᵥ W = (A * mat W).vec :=
  (submatrix_mulVec_equiv ..).trans (vec_mul_eq_mulVec A (mat W)).symm

variable [Fintype J] [DecidableEq J] {A : Matrix J I ℝ}

/-- The term A′ G₂ makes up for the variance that `A` takes away. -/
private theorem through_orthonormal (hA : A.opNorm ≤ 1) :
    through J' A * (through J' A)ᵀ + through J' (complement A) * (through J' (complement A))ᵀ = 1 := by
  simp only [through, transpose_submatrix, submatrix_mul_equiv]
  simp [← kroneckerMap_transpose, ← mul_kronecker_mul, ← kronecker_add, mul_transpose_add_complement hA]

/-- The message of a round is its bias plus just so much noise that the sum has variance 1. -/
theorem Params.tell_eq (L : Params) (hA : A.opNorm ≤ 1) (ω : J' → ℝ) :
    ∃ N : Matrix (J' × J) (I × J' ⊕ J × J') ℝ, bias A ω * (bias A ω)ᵀ + N * Nᵀ = 1 ∧
      ∀ x, L.tell A x ω = (noise L.K _).bind fun g => message L.K' L.ν (bias A ω *ᵥ x + N *ᵥ g) := by
  classical
  have factor : bias A ω = through J' A * reflectVector I ω := by
    ext q i
    simp [through, reflectVector, bias, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]
  -- The noise `g` is the pair (G, G₂).
  refine ⟨fromCols (through J' A * reflectNoise I ω) (through J' (complement A)), ?_, fun x => ?_⟩
  · rw [transpose_fromCols, fromCols_mul_fromRows, ← add_assoc, factor, ← through_orthonormal hA]
    simp only [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_add]
    simp only [← Matrix.mul_assoc, ← Matrix.add_mul, reflect_orthonormal, Matrix.one_mul]
  · simp only [Params.tell, noise_sum, Law.bind_bind, Law.map_bind, fromCols_mulVec_sumElim, factor, ← mulVec_mulVec,
      ← add_assoc, ← mulVec_add, reflect_eq]
    simp only [through_mulVec]
    rfl

end PlantedClique
