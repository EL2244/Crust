import AnyHardCode.Advice.Scale
import Shared.Complexity.PermGroups

/-! # Labels -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise commutatorElement

variable {V : Type} [Fintype V]

/-- Modulo the normal subgroup `R` of `H`, the *labels* `Λ` commute with a subgroup `M` of small index, and each is a
commutator of two of them. -/
structure AreLabels (s : Scale V) (H R M : Subgroup (Perm V)) (Λ : Finset (Perm V)) : Prop where
  kernel_le : R ≤ H
  normal : H ≤ Subgroup.normalizer (R : Set (Perm V))
  le : M ≤ H
  index : M.relIndex H ≤ s.bound 12
  few : #Λ ≤ s.bound 12
  mem : ∀ t ∈ Λ, t ∈ H
  commute : ∀ t ∈ Λ, ∀ m ∈ M, ⁅t, m⁆ ∈ R
  commutator : ∀ t ∈ Λ, ∃ a ∈ Λ, ∃ b ∈ Λ, t⁻¹ * ⁅a, b⁆ ∈ R

end AnyHardCode.Advice
