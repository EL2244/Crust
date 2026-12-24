import Shared.LinearAlgebra.Subspaces
import Shared.Algebra.Counting.Subspaces

/-! # A little linear algebra -/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

instance [Finite V] [Finite W] : Finite (V →ₗ[F] W) := DFunLike.finite _

instance [Finite V] (U : Submodule F V) : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective

variable (F) in
/-- The span of some rows. -/
abbrev rowSpan (u : ι → V) : Submodule F V := span F (Set.range u)

/-- The codimension of a subspace. -/
def codim (U : Submodule F V) : ℕ := finrank F V - finrank F U

variable [FiniteDimensional F V]

theorem finrank_add_codim (U : Submodule F V) : finrank F U + codim U = finrank F V :=
  Nat.add_sub_cancel' U.finrank_le

theorem finrank_quotient_eq_codim (U : Submodule F V) : finrank F (V ⧸ U) = codim U := U.finrank_quotient

theorem codim_anti {U U' : Submodule F V} (h : U ≤ U') : codim U' ≤ codim U :=
  Nat.sub_le_sub_left (finrank_mono h) _

theorem codim_comap [FiniteDimensional F W] {ψ : V →ₗ[F] W} (onto : Function.Surjective ψ) (U : Submodule F W) :
    codim (U.comap ψ) = codim U := by
  have h₁ := finrank_comap ψ U
  have h₂ := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 onto] at h₁ h₂
  rw [top_inf_eq] at h₁
  rw [finrank_top] at h₂
  unfold codim
  omega

/-- On a set `G`, dividing by a subspace `Θ` can be replaced by dividing by a few points of `G`. This matters because a
point of a short list is cheap to name and a general vector is not. -/
theorem exists_small_span (G : Set V) (Θ : Submodule F V) :
    ∃ B : Finset V, ↑B ⊆ G ∧ #B ≤ 2 * finrank F Θ ∧ ∀ x ∈ G, ∀ y ∈ G, x - y ∈ Θ → x - y ∈ span F (B : Set V) := by
  classical
  -- Take a basis among the differences that lie in `Θ`, and the two points that give each.
  let differences : Set V := {v | v ∈ Θ ∧ ∃ x ∈ G, ∃ y ∈ G, x - y = v}
  have few : finrank F (span F differences) ≤ finrank F Θ := finrank_mono (span_le.2 fun _ h => h.1)
  obtain ⟨v, mem, spans, -⟩ := exists_fun_fin_finrank_span_eq F differences
  choose x hx y hy same using fun i => (mem i).2
  refine ⟨univ.image x ∪ univ.image y, by simp [Set.range_subset_iff, hx, hy], ?_, fun a ha b hb inside => ?_⟩
  · grw [card_union_le, card_image_le, card_image_le, card_fin]
    omega
  · refine span_le.2 (Set.range_subset_iff.2 fun i => ?_) (spans.ge (subset_span ⟨inside, a, ha, b, hb, rfl⟩))
    rw [← same i]
    exact sub_mem (subset_span (by simp)) (subset_span (by simp))

end RandomShortening
