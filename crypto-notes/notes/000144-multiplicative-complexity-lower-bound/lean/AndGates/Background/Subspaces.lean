import AndGates.Definitions
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.Subspaces

/-! # Facts about subspaces over the field with two elements -/

namespace AndGates

open Module

variable {X : Type} [AddCommGroup X] [Module 𝔽₂ X] [Finite X]

scoped instance {Y : Type} [AddCommGroup Y] [Module 𝔽₂ Y] [Finite Y] : Finite (X →ₗ[𝔽₂] Y) := DFunLike.finite _

theorem card_submodule (U : Submodule 𝔽₂ X) : Nat.card U = 2 ^ finrank 𝔽₂ U := by
  rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod]

/-- A space of dimension `d` has at most `2 ^ d²` subspaces, since each is the image of a linear map. -/
theorem card_subspaces_le : Nat.card (Submodule 𝔽₂ X) ≤ 2 ^ finrank 𝔽₂ X ^ 2 := by
  refine (Nat.card_le_card_of_surjective (fun φ : X →ₗ[𝔽₂] X => LinearMap.range φ) fun W => ?_).trans_eq ?_
  · obtain ⟨_, complement⟩ := W.exists_isCompl
    exact ⟨_, Submodule.range_projection complement⟩
  · rw [natCard_eq_pow_finrank (K := 𝔽₂), finrank_linearMap, Nat.card_zmod, sq]

/-- One linear equation lowers the dimension by at most one. -/
theorem finrank_le_finrank_inf_ker (U : Submodule 𝔽₂ X) (l : X →ₗ[𝔽₂] 𝔽₂) :
    finrank 𝔽₂ U ≤ finrank 𝔽₂ ↥(U ⊓ LinearMap.ker l) + 1 := by
  have := Submodule.finrank_map_add_finrank_inf_ker l U
  have := (U.map l).finrank_le.trans_eq (finrank_self 𝔽₂)
  omega

/-- A linear map that is at most two-to-one loses at most one dimension. -/
theorem finrank_le_of_two_to_one {Y : Type} [AddCommGroup Y] [Module 𝔽₂ Y] (φ : X →ₗ[𝔽₂] Y) (v : X)
    (kernel : ∀ x, φ x = 0 → x = 0 ∨ x = v) (U : Submodule 𝔽₂ X) : finrank 𝔽₂ U ≤ finrank 𝔽₂ (U.map φ) + 1 := by
  have small : U ⊓ LinearMap.ker φ ≤ 𝔽₂ ∙ v := fun x hx => by obtain rfl | rfl := kernel x hx.2 <;> simp
  have line : finrank 𝔽₂ (𝔽₂ ∙ v) ≤ 1 := by simpa using finrank_span_le_card (R := 𝔽₂) {v}
  have := Submodule.finrank_mono small
  have := Submodule.finrank_map_add_finrank_inf_ker φ U
  omega

end AndGates
