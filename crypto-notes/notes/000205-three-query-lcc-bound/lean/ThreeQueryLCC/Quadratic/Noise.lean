import ThreeQueryLCC.Quadratic.Basic
import Shared.LinearAlgebra.VectorNorm

/-!
# The noise, one coordinate of the state at a time

Reading equation (7.1), `G (v ⊗ u) = M v ⊗ u + Δ v`, at the coordinate `k` of the second factor gives an equation
between ordinary matrices, `slice k = u k • M + defect k`. All the closure properties are computations with these
matrices.
-/

noncomputable section

namespace ThreeQueryLCC.Realization

open Matrix Finset

variable {X l m m' U : Type} [Fintype U] {M : X → Matrix m m' ℝ} (G : Realization M U) (x : X)

/-- The map from `v` to `G (v ⊗ u x)`, read at the coordinate `k` of the second factor. -/
def slice (k : U) : Matrix m m' ℝ := of fun i j => (G.block i j *ᵥ G.state x) k

/-- The map from `v` to the noise, read at the coordinate `k` of the second factor. -/
def defect (k : U) : Matrix m m' ℝ := G.slice x k - G.state x k • M x

theorem sum_state_sq : ∑ k, G.state x k ^ 2 = 1 := by
  simpa only [dotProduct, sq] using G.unit x

theorem sum_state_smul_slice : ∑ k, G.state x k • G.slice x k = M x := by
  ext i j
  rw [Matrix.sum_apply]
  exact G.entry x i j

variable [Fintype l] [Fintype m] [Fintype m']

/-- The noise is orthogonal to the signal, and stays so if a matrix `A` is applied to the first factor. -/
theorem sum_sq_mulVec_slice (A : Matrix l m ℝ) (v : m' → ℝ) :
    ∑ k, l2Norm (A *ᵥ G.slice x k *ᵥ v) ^ 2 =
      l2Norm (A *ᵥ M x *ᵥ v) ^ 2 + ∑ k, l2Norm (A *ᵥ G.defect x k *ᵥ v) ^ 2 := by
  have mean (y : l → ℝ) : ∑ k, G.state x k * (A *ᵥ G.slice x k *ᵥ v ⬝ᵥ y) = A *ᵥ M x *ᵥ v ⬝ᵥ y := by
    simp only [← G.sum_state_smul_slice x, sum_mulVec, mulVec_sum, sum_dotProduct, smul_mulVec, mulVec_smul,
      smul_dotProduct, smul_eq_mul]
  simp only [defect, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, l2Norm_sub_sq_real, l2Norm_real_smul, mul_pow,
    sq_abs, dotProduct_smul, smul_eq_mul, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mean,
    sum_state_sq, dotProduct_self_eq_l2Norm_sq]
  ring

theorem sum_sq_slice (v : m' → ℝ) : ∑ k, l2Norm (G.slice x k *ᵥ v) ^ 2 = l2Norm (M x *ᵥ v) ^ 2 + G.noise x v := by
  have coordinate (i k) : G.image x v i k = (G.slice x k *ᵥ v) i := by
    rw [image, Finset.sum_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  simp only [noise, dotProduct_self_eq_l2Norm_sq, add_sub_cancel]
  simp only [l2Norm_sq_real, coordinate]
  exact sum_comm

/-- The noise, in the form in which Definition 7.1 writes it. -/
theorem noise_eq (v : m' → ℝ) : G.noise x v = ∑ k, l2Norm (G.defect x k *ᵥ v) ^ 2 := by
  classical
  have := G.sum_sq_mulVec_slice x (1 : Matrix m m ℝ) v
  simp only [one_mulVec, sum_sq_slice] at this
  linarith

end ThreeQueryLCC.Realization
