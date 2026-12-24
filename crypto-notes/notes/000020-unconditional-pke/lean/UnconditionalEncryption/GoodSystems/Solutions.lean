import UnconditionalEncryption.Puzzles
import Shared.LinearAlgebra.Subspaces

/-!
# The solutions are independent linear functions of the string

The map from a string to its solutions is linear, and `ξ` is its transpose. So (Independence) says that every list of
solutions occurs.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix

variable {H L : ℕ}

/-- The solution with the identifier `y` and the hidden bit `η`. -/
def withHidden (y : Str L) (η : F2) : Str (L + 1) := Fin.snoc (α := fun _ => F2) y η

@[simp] theorem identifier_withHidden (y : Str L) (η : F2) : identifier (withHidden y η) = y := Fin.init_snoc ..

@[simp] theorem hiddenBit_withHidden (y : Str L) (η : F2) : hiddenBit (withHidden y η) = η := Fin.snoc_last (α := fun _ => F2) η y

theorem eq_withHidden {v : Str (L + 1)} {y : Str L} {η : F2} : v = withHidden y η ↔ identifier v = y ∧ hiddenBit v = η :=
  ⟨by rintro rfl; simp, by rintro ⟨rfl, rfl⟩; exact (Fin.snoc_init_self v).symm⟩

namespace PuzzleSystem
variable (S : PuzzleSystem H L)

theorem solution_add (b b' : S.Place → F2) (a : S.Puzzle) : S.solution (b + b') a = S.solution b a + S.solution b' a := by
  funext i
  simp [solution, add_mul, sum_add_distrib]

/-- The matrix of the map from a string to all its solutions. -/
def matrix : Matrix (S.Puzzle × Fin (L + 1)) S.Place F2 := of fun r p => if S.pos r.1 p.1 = p.2 then S.vec r.1 p.1 r.2 else 0

theorem matrix_mulVec (b : S.Place → F2) : S.matrix *ᵥ b = fun r => S.solution b r.1 r.2 := by
  funext r
  simp [mulVec, dotProduct, matrix, solution, Fintype.sum_prod_type, mul_comm]

theorem vecMul_matrix (l : S.Puzzle → Str (L + 1)) : (fun r => l r.1 r.2) ᵥ* S.matrix = S.stringParity l := by
  funext p
  simp [vecMul, dotProduct, matrix, stringParity, Fintype.sum_prod_type]

/-- Equation (11.1): a parity of the solutions is a parity of the string. -/
theorem stringParity_dotProduct (l : S.Puzzle → Str (L + 1)) (b : S.Place → F2) :
    S.stringParity l ⬝ᵥ b = ∑ a, l a ⬝ᵥ S.solution b a := by
  rw [← vecMul_matrix, ← dotProduct_mulVec, matrix_mulVec]
  exact Fintype.sum_prod_type _

variable {S}

/-- In a good system, every list of solutions occurs on some string. -/
theorem Good.solution_surjective (good : S.Good) : Function.Surjective S.solution := by
  intro V
  obtain ⟨b, hb⟩ := (S.matrix.exists_mulVec_eq_iff fun r => V r.1 r.2).2 fun l zero => by
    have : (fun a i => l (a, i)) = 0 := by
      by_contra nonzero
      exact good.independence _ nonzero ((S.vecMul_matrix _).symm.trans zero)
    rw [show l = 0 from funext fun r => congrFun (congrFun this r.1) r.2, zero_dotProduct]
  rw [matrix_mulVec] at hb
  exact ⟨b, funext fun a => funext fun i => congrFun hb (a, i)⟩

end PuzzleSystem
end UnconditionalEncryption
