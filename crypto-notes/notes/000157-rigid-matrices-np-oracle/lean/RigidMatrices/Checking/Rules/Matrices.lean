import RigidMatrices.Checking.Rules.Loops

/-!
# Vectors and dense matrices

These are written out entry by entry. An entry of a product costs a sum over the inner index.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

@[checkable] theorem Reads.matrix_of {Γ : Type} [Context Γ] {m : Slack} {T : Γ → ℕ} {ι κ D : Γ → Type} [∀ γ, Data (ι γ)]
    [∀ γ, Data (κ γ)] [∀ γ, Data (D γ)] {f : ∀ γ, ι γ → κ γ → D γ} (hf : Reads m T f) :
    Reads m T fun γ => Matrix.of (f γ) :=
  hf.of_read fun _ => rfl

namespace Rewrite

variable {ι κ μ α R S : Type}

section
variable {f g : ι → R}

@[checkable] theorem pi_eq {D : ι → Type} {f g : ∀ i, D i} : f = g ↔ ∀ i, f i = g i := funext_iff
@[checkable] theorem pi_zero [Zero R] : (0 : ι → R) = fun _ => 0 := rfl
@[checkable] theorem pi_one [One R] : (1 : ι → R) = fun _ => 1 := rfl
@[checkable] theorem pi_add [Add R] : f + g = fun i => f i + g i := rfl
@[checkable] theorem pi_sub [Sub R] : f - g = fun i => f i - g i := rfl
@[checkable] theorem pi_neg [Neg R] : -f = fun i => -f i := rfl
@[checkable] theorem pi_mul [Mul R] : f * g = fun i => f i * g i := rfl

@[checkable] theorem pi_sum [AddCommMonoid R] {s : Finset α} {F : α → ι → R} : ∑ a ∈ s, F a = fun i => ∑ a ∈ s, F a i :=
  sum_fn s F

attribute [checkable] Function.update_apply

end

variable {A B : Matrix ι κ R}

@[checkable] theorem matrix_eq : A = B ↔ ∀ u v, A u v = B u v := Matrix.ext_iff.symm
@[checkable] theorem matrix_zero [Zero R] : (0 : Matrix ι κ R) = of fun _ _ => 0 := rfl
@[checkable] theorem matrix_one [Zero R] [One R] [DecidableEq ι] : (1 : Matrix ι ι R) = diagonal fun _ => 1 := rfl
@[checkable] theorem matrix_add [Add R] : A + B = of fun u v => A u v + B u v := rfl
@[checkable] theorem matrix_sub [Sub R] : A - B = of fun u v => A u v - B u v := rfl
@[checkable] theorem matrix_neg [Neg R] : -A = of fun u v => -A u v := rfl
@[checkable] theorem matrix_smul [SMul S R] {c : S} : c • A = of fun u v => c • A u v := rfl

@[checkable] theorem matrix_mul [Mul R] [AddCommMonoid R] [Fintype κ] {B : Matrix κ μ R} :
    A * B = of fun u v => ∑ w, A u w * B w v := rfl

@[checkable] theorem matrix_sum [AddCommMonoid R] {s : Finset α} {F : α → Matrix ι κ R} :
    ∑ a ∈ s, F a = of fun u v => ∑ a ∈ s, F a u v := Matrix.ext fun _ _ => Matrix.sum_apply ..

end Rewrite

attribute [checkable] Matrix.transpose Matrix.map Matrix.diagonal Matrix.submatrix Matrix.trace Matrix.diag
  Matrix.mulVec Matrix.vecMul Matrix.vecMulVec dotProduct

end RigidMatrices
