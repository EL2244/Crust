import TwoRelators.Topology.Faces

/-! # Geometric simplices, in barycentric coordinates -/

noncomputable section

namespace TwoRelators.Realization

open AffineMap (lineMap)
open scoped unitInterval

/-- The space in which every complex is realized. -/
abbrev Point : Type := ℕ → ℝ

variable {K : FiniteComplex} {s s' : Finset ℕ} {u v : ℕ} {x : Point}

/-- The point that realizes the vertex `v`. -/
abbrev vertex (v : ℕ) : Point := Pi.single v 1

/-- The points whose coordinates are weights on the vertices in `s`. -/
def simplex (s : Finset ℕ) : Set Point := {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ s, x v = 0) ∧ ∑ v ∈ s, x v = 1}

theorem mem_of_ne_zero (hx : x ∈ simplex s) (hv : x v ≠ 0) : v ∈ s := by_contra fun h => hv (hx.2.1 v h)

theorem nonempty_of_mem (hx : x ∈ simplex s) : s.Nonempty := Finset.nonempty_of_sum_ne_zero (hx.2.2 ▸ one_ne_zero)

theorem vertex_mem (hv : v ∈ s) : vertex v ∈ simplex s :=
  ⟨(Pi.single_nonneg.2 zero_le_one : 0 ≤ vertex v), fun _ hu => Pi.single_eq_of_ne' (ne_of_mem_of_not_mem hv hu) _,
    by simp [hv]⟩

theorem convex_simplex (s : Finset ℕ) : Convex ℝ (simplex s) := fun x hx y hy a b ha hb sum =>
  ⟨fun v => add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)), fun v hv => by simp [hx.2.1 v hv, hy.2.1 v hv],
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2, sum]⟩

theorem convexHull_vertex (s : Finset ℕ) : convexHull ℝ (vertex '' s) = simplex s := by
  refine (convexHull_min (Set.image_subset_iff.2 fun _ => vertex_mem) (convex_simplex s)).antisymm fun x hx => ?_
  have : ∑ v ∈ s, x v • vertex v = x := funext fun v => by simpa [Pi.single_apply, eq_comm] using hx.2.1 v
  exact this ▸ (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v) hx.2.2 fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- A point lies in every simplex that contains its support. -/
theorem mem_simplex_of_support (hx : x ∈ simplex s) (h : ∀ v ∈ s, v ∉ s' → x v = 0) : x ∈ simplex s' := by
  have outside (v) (hv : v ∉ s') : x v = 0 := by_cases (h v · hv) (hx.2.1 v)
  refine ⟨hx.1, outside, ?_⟩
  rw [← hx.2.2, Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun v _ => outside v,
    Finset.sum_subset (Finset.subset_union_left (s₂ := s')) fun v _ => hx.2.1 v]

theorem simplex_mono (h : s ⊆ s') : simplex s ⊆ simplex s' := fun _ hx =>
  mem_simplex_of_support hx fun _ hv hv' => absurd (h hv) hv'

theorem eq_vertex (hx : x ∈ simplex {v}) : x = vertex v := by simpa [← convexHull_vertex] using hx

/-- An edge is parametrized by the coordinate of its second end. -/
theorem edge_coordinates (huv : u ≠ v) (hx : x ∈ simplex {u, v}) :
    x u + x v = 1 ∧ x v ∈ I ∧ lineMap (vertex u) (vertex v) (x v) = x := by
  rw [← convexHull_vertex, Finset.coe_pair, Set.image_pair, convexHull_pair, segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simpa [AffineMap.lineMap_apply_module, huv, huv.symm] using ht

/-- An average, weighted by the coordinates of a point, involves only the vertices of a simplex that contains it. -/
theorem average_eq {M : Type} [AddCommGroup M] [Module ℝ M] (hx : x ∈ simplex s) (h : s ⊆ s') (f : ℕ → M) :
    ∑ v ∈ s', x v • f v = ∑ v ∈ s, x v • f v :=
  (Finset.sum_subset h fun v _ hv => by rw [hx.2.1 v hv, zero_smul]).symm

/-! ## Unions of simplices -/

/-- The union of the simplices of a family. -/
def body (F : Set (Finset ℕ)) : Set Point := {x | ∃ s ∈ F, x ∈ simplex s}

theorem body_insert (s : Finset ℕ) (F : Set (Finset ℕ)) : body (insert s F) = body F ∪ simplex s := by
  ext x; simp [body, or_comm]

/-- **The realization in barycentric coordinates.** Its points are the weightings of the vertices of a face. -/
theorem mem_realization :
    x ∈ K.realization ↔ ∃ s ∈ K.faces, (∀ v, 0 ≤ x v) ∧ (∀ v ∉ s, x v = 0) ∧ ∑ v ∈ s, x v = 1 := by
  have face (s : Finset ℕ) : (⇑) '' convexHull ℝ ((fun v : ℕ => Finsupp.single v (1 : ℝ)) '' s) = simplex s := by
    refine ((Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] Point).image_convexHull _).trans ?_
    simp [← convexHull_vertex, Set.image_image, Finsupp.lcoeFun, Finsupp.single_eq_pi_single]
  open Geometry.SimplicialComplex in
  simp only [FiniteComplex.realization, space, onFinsupp, ofAffineIndependent, PreAbstractSimplicialComplex.map,
    Set.biUnion_image, Finset.coe_image, Set.image_iUnion₂, face]
  simp only [Set.mem_iUnion, exists_prop, simplex, Set.mem_ofPred_eq]

theorem realization_eq_body (K : FiniteComplex) : K.realization = body K.faces := Set.ext fun _ => mem_realization

theorem simplex_subset_realization (hs : s ∈ K.faces) : simplex s ⊆ K.realization :=
  fun _ hx => mem_realization.2 ⟨s, hs, hx⟩

end TwoRelators.Realization
