import MatchingSDP.Formulations.Basic
import Shared.Algebra.Graphs.Basic

/-!
# Faces and projections of 0/1 polytopes

Every reduction of Section 6 passes to a face and projects it. Here the two operations are described by what they do to
the vertices, so that the reductions can be purely combinatorial.
-/

namespace MatchingSDP

open Finset
open SimpleGraph (isMatching_iff isPerfectMatching_iff)

/-- The face on which a valid inequality is tight is spanned by the points at which it is tight. -/
theorem convexHull_face {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} (f : E →ₗ[ℝ] ℝ) {c : ℝ}
    (valid : ∀ x ∈ X, f x ≤ c) : convexHull ℝ X ∩ {x | f x = c} = convexHull ℝ (X ∩ {x | f x = c}) := by
  refine Set.Subset.antisymm (fun x ⟨hx, tight⟩ => ?_) (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_min Set.inter_subset_right (convex_hyperplane f.isLinear c)))
  refine (convexHull_min (t := {x | f x ≤ c ∧ (f x = c → x ∈ convexHull ℝ (X ∩ {x | f x = c}))})
    (fun y hy => ⟨valid y hy, fun h => subset_convexHull ℝ _ ⟨hy, h⟩⟩) ?convex hx).2 tight
  rintro y ⟨y₀, hy⟩ z ⟨z₀, hz⟩ a b ha hb hab
  obtain rfl | ha' := ha.eq_or_lt
  · simpa [show b = 1 by linarith] using ⟨z₀, hz⟩
  obtain rfl | hb' := hb.eq_or_lt
  · simpa [show a = 1 by linarith] using ⟨y₀, hy⟩
  have slack : c - f (a • y + b • z) = a * (c - f y) + b * (c - f z) := by
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination -c * hab
  have := mul_nonneg ha (sub_nonneg.2 y₀)
  have := mul_nonneg hb (sub_nonneg.2 z₀)
  exact ⟨by linarith, fun h => convex_convexHull ℝ _ (hy (mul_left_cancel₀ ha'.ne' (by linarith)))
    (hz (mul_left_cancel₀ hb'.ne' (by linarith))) ha hb hab⟩

variable {ι κ : Type} {family : Set (Set ι)} {r : ℕ}

/-- Keeping only the vertices at which some valid inequalities are tight does not increase the size. -/
theorem HasFormulation.face {J : Type} [Fintype J] (h : HasFormulation (polytope family) r)
    (f : J → (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (valid : ∀ S ∈ family, ∀ j, f j (incidence S) ≤ c) :
    HasFormulation (polytope {S ∈ family | ∀ j, f j (incidence S) = c}) r := by
  have := h.slice (∑ j, f j) (∑ _j : J, c)
  rw [polytope, convexHull_face _ (Set.forall_mem_image.2 fun S hS =>
    (LinearMap.sum_apply ..).trans_le (sum_le_sum fun j _ => valid S hS j)), ← Set.image_inter_preimage] at this
  rw [polytope]
  convert this using 3
  exact Set.ext fun S => and_congr_right fun hS => by
    simp [-sum_const, sum_eq_sum_iff_of_le fun j _ => valid S hS j]

/-- Nor does replacing each set `S` by `F S`, if a linear map does that to the incidence vectors. -/
theorem HasFormulation.map (h : HasFormulation (polytope family) r) (F : Set ι → Set κ) (ψ : κ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (agree : ∀ S ∈ family, ∀ k, ψ k (incidence S) = incidence (F S) k) : HasFormulation (polytope (F '' family)) r := by
  have := h.image (.pi ψ)
  rwa [polytope, LinearMap.image_convexHull, Set.image_image,
    Set.image_congr (f := fun S => LinearMap.pi ψ (incidence S)) fun S hS => funext (agree S hS),
    ← Set.image_image] at this

/-- The projection to the coordinates `g k`. -/
theorem HasFormulation.project (h : HasFormulation (polytope family) r) (g : κ → ι) :
    HasFormulation (polytope (Set.preimage g '' family)) r :=
  h.map _ (fun k => .proj (g k)) fun _ _ _ => rfl

open Classical in
/-- The perfect matchings form a face of every polytope of matchings that contains them. -/
theorem HasFormulation.perfectMatching_face {V : Type} [Fintype V] {Γ : SimpleGraph V} {family : Set (Set (Sym2 V))}
    (h : HasFormulation (polytope family) r) (matching : ∀ M ∈ family, Γ.IsMatching M)
    (perfect : ∀ M, Γ.IsPerfectMatching M → M ∈ family) : HasFormulation (perfectMatchingPolytope Γ) r := by
  have degree {M} (hM : Γ.IsMatching M) (v : V) :
      total {e | v ∈ e} (incidence M) = if ∃ e ∈ M, v ∈ e then 1 else 0 := by
    simp only [total_apply, incidence_apply]
    split_ifs with covered
    · obtain ⟨e, he, hv⟩ := covered
      refine (sum_eq_single_of_mem e (by simpa) fun f hf ne => ?_).trans (ite_eq_left he)
      exact ite_eq_right fun mem => ne ((isMatching_iff.1 hM).2 f mem e he v (mem_filter.1 hf).2 hv)
    · exact sum_eq_zero fun e he => ite_eq_right fun mem => covered ⟨e, mem, (mem_filter.1 he).2⟩
  have := h.face (fun v => total {e | v ∈ e}) 1 fun M hM v => by rw [degree (matching M hM)]; split_ifs <;> norm_num
  have tight {M} (hM : M ∈ family) : (∀ v, total {e | v ∈ e} (incidence M) = 1) ↔ Γ.IsPerfectMatching M := by
    simp only [degree (matching M hM), isPerfectMatching_iff, matching M hM, true_and, one_ne_zero.ite_eq_left_iff]
  rw [perfectMatchingPolytope]
  convert this using 2
  exact Set.ext fun M => ⟨fun hM => ⟨perfect M hM, (tight (perfect M hM)).2 hM⟩, fun hM => (tight hM.1).1 hM.2⟩

end MatchingSDP
