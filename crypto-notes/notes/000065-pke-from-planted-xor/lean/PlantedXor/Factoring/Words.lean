import Shared.Complexity.Definitions.Bits

/-!
# Products of public and secret matrices

Section 12 writes a matrix as `P₀ (Z₁ ⊗ I) P₁ ⋯ (Z_Λ ⊗ I) P_Λ`, with public `P i` and small secret `Z i`. So that all factors
have one shape, we let each of them be a sum `P + Z ⊗ I`. A public factor has `Z = 0`, and a secret one has `P = 0`.
-/

noncomputable section
namespace PlantedXor
open Complexity Matrix
open scoped Kronecker

/-- The public part of a product with `Λ` square factors, indexed by `X`: a rectangular matrix at each end, and the public
summands of the factors. -/
abbrev Word (A B X : Type) (Λ : ℕ) : Type := Matrix A X F2 × (Fin Λ → Matrix X X F2) × Matrix X B F2

variable {A B R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] {Λ : ℕ}

/-- The product, for the secret matrices `Z i`. The digits of `I` are spare in all of them. -/
def wordValue (w : Word A B (R × I) Λ) (Z : Fin Λ → Matrix R R F2) : Matrix A B F2 :=
  w.1 * (List.ofFn fun i => w.2.1 i + Z i ⊗ₖ (1 : Matrix I I F2)).prod * w.2.2

namespace Factoring
variable {X A' B' : Type} [Fintype X] [DecidableEq X]

/-- The product of all the matrices of a word. -/
def product (w : Word A B X Λ) : Matrix A B F2 := w.1 * (List.ofFn w.2.1).prod * w.2.2

/-- The word with its secrets filled in. -/
def withSecrets (w : Word A B (R × I) Λ) (Z : Fin Λ → Matrix R R F2) : Word A B (R × I) Λ :=
  (w.1, fun i => w.2.1 i + Z i ⊗ₖ (1 : Matrix I I F2), w.2.2)

theorem wordValue_eq (w : Word A B (R × I) Λ) (Z : Fin Λ → Matrix R R F2) : wordValue w Z = product (withSecrets w Z) := rfl

/-! ## Selecting rows and columns, and extending a matrix by zeros -/

/-- The matrix that selects the rows `f x`. -/
def pickRows (f : A → X) : Matrix A X F2 := submatrix 1 f id

/-- The matrix that selects the columns `f y`. -/
def pickCols (f : B → X) : Matrix X B F2 := submatrix 1 id f

theorem pickRows_mul (f : A → X) (M : Matrix X B F2) : pickRows f * M = M.submatrix f id := one_submatrix_mul f (.refl X) M

theorem mul_pickCols (M : Matrix A X F2) (f : B → X) : M * pickCols f = M.submatrix id f := mul_submatrix_one (.refl X) f M

theorem submatrix_eq_mul (M : Matrix X X F2) (f : A → X) (g : B → X) : M.submatrix f g = pickRows f * M * pickCols g := by
  rw [pickRows_mul, mul_pickCols]
  rfl

variable [Fintype A] [Fintype B] [DecidableEq A'] [DecidableEq B']

/-- The matrix `M`, moved to the rows `φ x` and the columns `ψ y`. -/
def extend (φ : A → A') (ψ : B → B') (M : Matrix A B F2) : Matrix A' B' F2 := pickCols φ * M * pickRows ψ

theorem extend_apply {φ : A → A'} {ψ : B → B'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (M : Matrix A B F2)
    (x : A) (y : B) : extend φ ψ M (φ x) (ψ y) = M x y := by
  classical
  simp [extend, pickRows, pickCols, Matrix.mul_apply, Matrix.one_apply, hφ.eq_iff, hψ.eq_iff]

end Factoring
end PlantedXor
