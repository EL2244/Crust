import PlainMinRank.Definitions

/-! # Matrices that act on one part of an index -/

noncomputable section
namespace PlainMinRank
open Complexity Matrix
open scoped Kronecker

variable {P A B : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A matrix on the first part of the index, as a matrix on the whole index. -/
def onFirstPart (e : P ≃ A × B) : Matrix A A F2 →ₐ[F2] Matrix P P F2 :=
  ((kroneckerAlgEquiv _ _ F2).trans (reindexAlgEquiv F2 F2 e.symm)).toAlgHom.comp Algebra.TensorProduct.includeLeft

theorem onFirstPart_apply (e : P ≃ A × B) (G x y) :
    onFirstPart e G x y = G (e x).1 (e y).1 * if (e x).2 = (e y).2 then 1 else 0 := by
  simp [onFirstPart, Matrix.one_apply]

theorem onFirstPart_eq (e : P ≃ A × B) (G) : onFirstPart e G = (G ⊗ₖ (1 : Matrix B B F2)).submatrix e e :=
  Matrix.ext (onFirstPart_apply e G)

end PlainMinRank
