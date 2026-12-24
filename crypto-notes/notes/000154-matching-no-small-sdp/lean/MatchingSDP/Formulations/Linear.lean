import MatchingSDP.Formulations.Basic
import Shared.LinearAlgebra.Jensen

/-!
# Linear formulations

A linear formulation is a semidefinite one that uses only the diagonal of its matrix. We build linear formulations from
the nonnegative vectors by slicing and projecting.
-/

namespace MatchingSDP

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {K : Set E} {r : ℕ}

/-- The nonnegative vectors are the diagonals of the psd matrices. -/
theorem HasLinearFormulation.hasFormulation (h : HasLinearFormulation K r) : HasFormulation K r := by
  obtain ⟨L, ψ, rfl⟩ := h
  let diag := (Matrix.diagLinearMap (Fin r) ℝ ℝ).toAffineMap
  refine ⟨_, ψ.comp diag, ⟨L.comap diag, rfl⟩, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨y, ⟨mem, nonneg⟩, rfl⟩
    have same : diag (.diagonal y) = y := Matrix.diag_diagonal y
    exact ⟨.diagonal y, ⟨by rwa [AffineSubspace.mem_comap, same], .diagonal nonneg⟩, congrArg ψ same⟩
  · rintro _ ⟨Y, ⟨mem, psd⟩, rfl⟩
    exact ⟨Y.diag, ⟨mem, fun _ => psd.diag_nonneg⟩, rfl⟩

theorem HasLinearFormulation.image (h : HasLinearFormulation K r) (f : E →ₗ[ℝ] F) :
    HasLinearFormulation (f '' K) r := by
  obtain ⟨L, ψ, rfl⟩ := h
  exact ⟨L, f.toAffineMap.comp ψ, Set.image_image ..⟩

theorem HasLinearFormulation.slice (h : HasLinearFormulation K r) (f : E →ₗ[ℝ] F) (c : F) :
    HasLinearFormulation (K ∩ {x | f x = c}) r := by
  obtain ⟨L, ψ, rfl⟩ := h
  refine ⟨L ⊓ (levelSet f c).comap ψ, ψ, ?_⟩
  rw [← Set.image_inter_preimage]
  exact congrArg _ (Set.ext fun _ => by simp [AffineSubspace.mem_inf_iff, and_right_comm])

theorem HasLinearFormulation.convex (h : HasLinearFormulation K r) : Convex ℝ K := by
  obtain ⟨L, ψ, rfl⟩ := h
  exact (L.convex.inter (convex_Ici 0)).affine_image ψ

variable {A : Type} [Fintype A]

theorem hasLinearFormulation_nonneg (size : Fintype.card A ≤ r) :
    HasLinearFormulation {y : A → ℝ | ∀ a, 0 ≤ y a} r := by
  obtain ⟨g⟩ : Nonempty (A ↪ Fin r) := Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨⊤, (LinearMap.funLeft ℝ ℝ g).toAffineMap, subset_antisymm (fun y hy => ?_) ?_⟩
  · refine ⟨fun i => |Function.extend g y 0 i|, ⟨trivial, fun _ => abs_nonneg _⟩, funext fun a => ?_⟩
    simpa [g.injective.extend_apply] using hy a
  · rintro _ ⟨y, hy, rfl⟩ a
    exact hy.2 (g a)

/-- A polytope needs no larger a formulation than its number of vertices. -/
theorem hasLinearFormulation_convexHull_range (p : A → E) (size : Fintype.card A ≤ r) :
    HasLinearFormulation (convexHull ℝ (Set.range p)) r := by
  convert ((hasLinearFormulation_nonneg size).slice (total .univ) 1).image (Fintype.linearCombination ℝ p)
  ext x
  simp [mem_convexHull_range_iff, Fintype.linearCombination_apply, and_assoc]

end MatchingSDP
