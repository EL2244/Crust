import ModThree.Rank.LeadingPart
import Shared.Algebra.MvPolynomial.Functions

/-!
# The number of mistakes is a rank

For a basis `b` of the functions on a finite set, `leftMulMatrix b g` is the matrix of multiplication by `g`.
-/

noncomputable section

namespace ModThree

open Finset Matrix Module Algebra Kronecker
open scoped TensorProduct

variable {I J K Ω Ω₁ Ω₂ σ : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
theorem card_index [Fintype Ω] (b : Basis I K (Ω → K)) : Fintype.card I = Fintype.card Ω := by
  simp [← finrank_eq_card_basis b]

/-- In every basis, the rank of multiplication by `g` is the number of points where `g` is not zero. -/
theorem rank_leftMulMatrix [Fintype Ω] [DecidableEq K] (b : Basis I K (Ω → K)) (g : Ω → K) :
    (leftMulMatrix b g).rank = hammingNorm g := by
  classical
  have on_points : lmul K (Ω → K) g = (diagonal g).mulVecLin :=
    LinearMap.ext fun h => funext fun x => (mulVec_diagonal g h x).symm
  rw [rank_eq_finrank_range_toLin _ b b, leftMulMatrix_apply, toLin_toMatrix, on_points, ← Matrix.rank, rank_diagonal,
    Fintype.card_subtype, hammingNorm]

/-- If each variable raises degrees by at most one, a polynomial of degree `d` raises them by at most `d`. -/
theorem raises_of_degree {b : Basis I K (Ω → K)} {deg : I → ℤ} {v : Ω → σ → K} {P : Ω → K} {d : ℕ}
    (hv : ∀ i, Raises deg (leftMulMatrix b fun x => v x i) 1) (hP : HasDegreeLEIn v P d) :
    Raises deg (leftMulMatrix b P) d := by
  induction hP using HasDegreeLEIn.induction with
  | const a d =>
    rw [show (fun _ : Ω => a) = a • 1 by ext; simp, map_smul, map_one]
    exact (Raises.one.smul a).mono (by omega)
  | add f g d _ _ hf hg => exact map_add (leftMulMatrix b) f g ▸ hf.add hg
  | mul_coord f d i _ hf => exact map_mul (leftMulMatrix b) f _ ▸ hf.mul (hv i)

/-! ## The products of two bases -/

variable [Fintype Ω₂] [DecidableEq Ω₂] (split : Ω ≃ Ω₁ × Ω₂) (b₁ : Basis I K (Ω₁ → K)) (b₂ : Basis J K (Ω₂ → K))

variable (K) in
/-- The functions on a product of two sets are the tensor product of the functions on each. -/
def productEquiv : (Ω₁ → K) ⊗[K] (Ω₂ → K) ≃ₗ[K] Ω → K :=
  _root_.TensorProduct.piScalarRight K K (Ω₁ → K) Ω₂ ≪≫ₗ (LinearEquiv.curry K K Ω₂ Ω₁).symm ≪≫ₗ
    .funCongrLeft K K (split.trans (.prodComm _ _))

theorem productEquiv_tmul (g₁ : Ω₁ → K) (g₂ : Ω₂ → K) (x : Ω) :
    productEquiv K split (g₁ ⊗ₜ g₂) x = g₁ (split x).1 * g₂ (split x).2 := by
  simp [productEquiv, Function.uncurry, mul_comm]

/-- So the products of basis functions form a basis. -/
def productBasis : Basis (I × J) K (Ω → K) := (b₁.tensorProduct b₂).map (productEquiv K split)

theorem leftMulMatrix_productBasis {g : Ω → K} (g₁ : Ω₁ → K) (g₂ : Ω₂ → K)
    (h : ∀ x, g x = g₁ (split x).1 * g₂ (split x).2) :
    leftMulMatrix (productBasis split b₁ b₂) g = leftMulMatrix b₁ g₁ ⊗ₖ leftMulMatrix b₂ g₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have image : g * productBasis split b₁ b₂ (j₁, j₂) = productEquiv K split ((g₁ * b₁ j₁) ⊗ₜ (g₂ * b₂ j₂)) :=
    funext fun x => by simp [productBasis, productEquiv_tmul, h, mul_mul_mul_comm]
  rw [leftMulMatrix_eq_repr_mul, image]
  simp [productBasis, leftMulMatrix_eq_repr_mul, mul_comm]

theorem leftMulMatrix_fst (g : Ω₁ → K) :
    leftMulMatrix (productBasis split b₁ b₂) (fun x => g (split x).1) = leftMulMatrix b₁ g ⊗ₖ 1 := by
  rw [leftMulMatrix_productBasis split b₁ b₂ g 1 (by simp), map_one]

theorem leftMulMatrix_snd (g : Ω₂ → K) :
    leftMulMatrix (productBasis split b₁ b₂) (fun x => g (split x).2) = 1 ⊗ₖ leftMulMatrix b₂ g := by
  rw [leftMulMatrix_productBasis split b₁ b₂ 1 g (by simp), map_one]

end ModThree
