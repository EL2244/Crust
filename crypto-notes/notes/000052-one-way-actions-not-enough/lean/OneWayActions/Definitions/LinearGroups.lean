import Shared.Complexity.Definitions.Encoding
import Shared.Cryptography.Definitions.Encodings

/-! # Linear groups, and the subgroups in which Theorem 6.1(b) makes the action easy -/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Matrix MatrixGroups
open Matrix.SpecialLinearGroup (toGL toGL_injective)

variable {F : Type} [Field F] {n : ℕ}

/-- Machines and circuits read and write a member of `GLₙ(F)` or `SLₙ(F)` as the table of its entries. -/
instance [Coded F] : Coded (GL (Fin n) F) := .comap Units.val Units.val_injective
instance [Bits F] : Bits (GL (Fin n) F) := bitsOfInjective Units.val Units.val_injective
instance [Coded F] : Coded SL(n, F) := .comap toGL toGL_injective
instance [Bits F] : Bits SL(n, F) := bitsOfInjective toGL toGL_injective

variable (H : Subgroup (GL (Fin n) F))

/-- In some basis, every member of `H` permutes and scales the basis vectors. -/
def IsMonomial : Prop :=
  ∃ b : Module.Basis (Fin n) F (Fin n → F), ∀ h ∈ H, ∀ i, ∃ (j : Fin n) (c : F), h.val *ᵥ b i = c • b j

/-- `H` preserves a subspace of dimension between `n / 4` and `3 n / 4`. -/
def KeepsMiddleSubspace : Prop :=
  ∃ V : Submodule F (Fin n → F), n ≤ 4 * Module.finrank F V ∧ 4 * Module.finrank F V ≤ 3 * n ∧
    ∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V

/-- The three kinds of subgroup in Theorem 6.1(b). -/
def IsEasy : Prop := Group.IsSolvable H ∨ IsMonomial H ∨ KeepsMiddleSubspace H

end OneWayActions
