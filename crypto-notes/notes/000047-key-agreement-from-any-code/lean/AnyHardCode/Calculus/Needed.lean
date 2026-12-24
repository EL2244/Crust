import AnyHardCode.Calculus.Linear
import Shared.LinearAlgebra.Subspaces

/-! # Inputs that a gate cannot do without

If no witness avoids certain inputs, then their shares determine the secret linearly, and one of them is true. -/

noncomputable section
namespace AnyHardCode
open Complexity Matrix

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι τ : Type} [Fintype ι] [Coded ι] [Fintype τ] [Coded τ]

/-- The sharings of 1 for this gate are the coefficients with which the shares at `source t` add up to the secret. -/
@[efficient] def Gate.decoders (Ξ : Gate F ι) (source : τ → ι) : Gate F τ :=
  .ofEquations (fun s k (r : Option ι) => ∑ t, Submodule.rows Ξ r (some (source t)) * k t - s * Submodule.rows Ξ r none)
    fun a _ _ _ _ _ => by
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ a, ← Finset.mul_sum]
      ring

theorem Gate.decodes {Ξ : Gate F ι} {source : τ → ι} (needed : ∀ s c, Ξ.Shares s c → (∀ t, c (source t) = 0) → s = 0) {s : F}
    {c : ι → F} (h : Ξ.Shares s c) : ∑ t, (Ξ.decoders source).witness t * c (source t) = s := by
  let shares : Matrix (Option ι) τ F := .of fun r t => Submodule.rows Ξ r (some (source t))
  let secrets (r : Option ι) : F := Submodule.rows Ξ r none
  have decoder (k : τ → F) : (Ξ.decoders source).Shares 1 k ↔ shares *ᵥ k = secrets := by
    simp [decoders, sub_eq_zero, funext_iff, mulVec, dotProduct, shares, secrets]
  -- These equations have a solution, since no combination of them reads `0 = 1`.
  obtain ⟨k, solves⟩ := (exists_mulVec_eq_iff shares secrets).2 fun y zero =>
    needed _ _ (shares_parts.2 (Submodule.project_mem Ξ y)) (congrFun zero)
  -- Every sharing is a combination of the rows.
  obtain ⟨y, atShares, atSecret⟩ : ∃ y, y ᵥ* shares = c ∘ source ∧ y ⬝ᵥ secrets = s :=
    have entry := congrFun (Submodule.project_of_mem h)
    ⟨_, funext fun t => entry (some (source t)), entry none⟩
  rw [← atSecret, ← (decoder _).1 (shares_witness ((decoder k).2 solves) one_ne_zero), dotProduct_mulVec, atShares]
  exact dotProduct_comm ..

open Classical in
/-- If every witness uses one of the inputs `source t`, then one of them is true. -/
@[efficient] def needed (Ξ : Gate F ι) (A : ι → Line F) (source : τ → ι)
    (needed : ∀ s c, Ξ.Shares s c → (∀ t, c (source t) = 0) → s = 0) : gate Ξ A ⊢ ⋁ t, A (source t) :=
  linear Ξ (.any F τ) source (fun t => t) (Ξ.decoders source).witness (fun t => .refl (A (source t))) fun s c h => by
    simpa using Gate.decodes needed h

end AnyHardCode
