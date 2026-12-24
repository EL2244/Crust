import RelationGap.Background.Homology.Chains

/-!
# Cones on affine chains

In a convex space, an affine cycle is the boundary of its cone.
-/

noncomputable section

open Finsupp (single)

namespace RelationGap

variable {Z : Type} [TopologicalSpace Z] [TopologicalConvexSpace Z] {m n : ℕ}

variable (Z) in
/-- The combinations of affine simplices. -/
def affineChains (n : ℕ) : Submodule ℤ (Chain Z n) := spanned fun σ => ∃ v, σ = affine v

theorem boundary_mem_affineChains {z : Chain Z (n + 1)} (hz : z ∈ affineChains Z (n + 1)) :
    boundary z ∈ affineChains Z n :=
  boundary_mem_spanned hz fun _ i ⟨v, h⟩ => ⟨_, h ▸ affine_comp_face v i⟩

theorem map_mem_affineChains (v : Fin (m + 1) → Z) {z : Chain (Δ m) n} (hz : z ∈ affineChains (Δ m) n) :
    Chain.map (affine v) z ∈ affineChains Z n :=
  map_mem_spanned hz fun _ ⟨w, h⟩ => ⟨_, h ▸ affine_comp_affine v w⟩

/-- The cone with apex `b`. -/
def cone (b : Z) : Chain Z n →ₗ[ℤ] Chain Z (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ fun σ => affine (Fin.cons b fun i => σ (vertex i))

theorem cone_single (b : Z) (σ : C(Δ n, Z)) :
    cone b (single σ 1) = single (affine (Fin.cons b fun i => σ (vertex i))) 1 := Finsupp.mapDomain_single

theorem cone_mem_affineChains (b : Z) (z : Chain Z n) : cone b z ∈ affineChains Z (n + 1) :=
  apply_mem_of_spanned (P := fun _ => True) _ (fun _ _ => trivial) fun σ _ =>
    cone_single b σ ▸ single_mem_spanned ⟨_, rfl⟩

theorem boundary_cone_zero (b : Z) {z : Chain Z 0} (hz : augmentation z = 0) : boundary (cone b z) = z := by
  have := apply_eq_of_single (boundary ∘ₗ cone b) (.id - augmentation.smulRight (single (.const _ b) 1)) z fun σ => by
    simp [cone_single, boundary_single_one, ← eq_const_of_degree_zero]
  simpa [hz] using this

theorem boundary_cone (b : Z) {z : Chain Z (n + 1)} (hz : z ∈ affineChains Z (n + 1)) (hcycle : boundary z = 0) :
    boundary (cone b z) = z := by
  have := apply_eq_of_spanned (boundary ∘ₗ cone b) (.id - cone b ∘ₗ boundary) hz <| by
    rintro _ ⟨v, rfl⟩
    have faces (i : Fin (n + 2)) : (fun j => (Fin.cons b v : Fin (n + 3) → Z) (i.succ.succAbove j)) =
        Fin.cons b fun j => v (i.succAbove j) := by
      funext j; cases j using Fin.cases <;> simp
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cone_single, boundary_single, map_sum,
      map_smul, affine_comp_face, affine_vertex]
    rw [Fin.sum_univ_succ]
    simp only [faces, Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove, Fin.cons_succ, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simpa [hcycle] using this

end RelationGap
