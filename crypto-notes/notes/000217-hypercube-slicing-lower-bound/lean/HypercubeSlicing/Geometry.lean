import HypercubeSlicing.Slicing
import HypercubeSlicing.Constructions

/-!
# The same theorem in the language of affine geometry

Our vertices are strings of bits, and our hyperplanes are equations. This file shows that our edges, hyperplanes and slicing
are what Mathlib's `hammingDist`, `AffineSubspace` and `SOppSide` describe, and translates Theorem 1.1.
-/

namespace HypercubeSlicing

open Finset Module AffineSubspace Cube

variable {ι γ : Type}

/-! ## Vertices and edges -/

/-- A vertex as a point of real space. -/
def point (x : Vertex ι) : ι → ℝ := fun i => if x i then 1 else 0

theorem range_subset_iff_exists_point {u : ι → ℝ} : Set.range u ⊆ {0, 1} ↔ ∃ x, u = point x := by
  rw [show ({0, 1} : Set ℝ) = Set.range fun b : Bool => if b then 1 else 0 by simp [Bool.range_eq]]
  exact Set.range_subset_range_iff_exists_comp

variable [Fintype ι]

theorem Hyperplane.eval_eq_dotProduct (ℓ : Hyperplane ι) (x : Vertex ι) : ℓ.eval x = ℓ.w ⬝ᵥ point x - ℓ.c := by
  simp [eval, dotProduct, point]

variable [DecidableEq ι]

theorem hammingDist_point_eq_one {x y : Vertex ι} : hammingDist (point x) (point y) = 1 ↔ ∃ i, y = flipAt i x := by
  simp only [hammingDist, card_eq_one, Finset.ext_iff, funext_iff]
  refine exists_congr fun i => forall_congr' fun j => ?_
  rw [mem_filter_univ, mem_singleton, flipAt_apply, point, point]
  cases x j <;> cases y j <;> simp

/-! ## Hyperplanes -/

/-- The affine subspace `H` is the set of solutions of the equation `⟨w, u⟩ = c`. -/
def Hyperplane.IsEquationOf (ℓ : Hyperplane ι) (H : AffineSubspace ℝ (ι → ℝ)) : Prop := ∀ u, u ∈ H ↔ ℓ.w ⬝ᵥ u = ℓ.c

/-- Every affine subspace of codimension one has an equation. -/
theorem exists_isEquationOf {H : AffineSubspace ℝ (ι → ℝ)} (codim : finrank ℝ H.direction + 1 = Fintype.card ι) :
    ∃ ℓ : Hyperplane ι, ℓ.IsEquationOf H := by
  obtain rfl | ⟨p, hp⟩ := H.eq_bot_or_nonempty
  · exact ⟨⟨0, 1⟩, fun u => by simp [notMem_bot]⟩
  rw [← finrank_fintype_fun_eq_card ℝ] at codim
  obtain ⟨f, nonzero, le⟩ := H.direction.exists_le_ker_of_lt_top (Submodule.lt_top_of_finrank_lt_finrank (by omega))
  have kernel : H.direction = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq le (by linarith [Dual.finrank_ker_add_one_of_ne_zero nonzero])
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℝ ι).surjective f
  exact ⟨⟨w, w ⬝ᵥ p⟩, fun u => by simp [← vsub_right_mem_direction_iff_mem hp, kernel, sub_eq_zero]⟩

/-- Conversely, the solutions of an equation with `w ≠ 0` form an affine subspace of codimension one. -/
theorem Hyperplane.exists_subspace (ℓ : Hyperplane ι) (hw : ℓ.w ≠ 0) :
    ∃ H : AffineSubspace ℝ (ι → ℝ), finrank ℝ H.direction + 1 = Fintype.card ι ∧ ℓ.IsEquationOf H := by
  have nonzero : dotProductEquiv ℝ ι ℓ.w ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hw
  obtain ⟨p, hp⟩ := LinearMap.surjective_iff_ne_zero.2 nonzero ℓ.c
  refine ⟨mk' p (LinearMap.ker (dotProductEquiv ℝ ι ℓ.w)), ?_, fun u => by simp [mem_mk', ← hp, sub_eq_zero]⟩
  rw [direction_mk', Dual.finrank_ker_add_one_of_ne_zero nonzero, finrank_fintype_fun_eq_card]

/-! ## Slicing -/

/-- A hyperplane slices an edge exactly when, in Mathlib's sense, the two ends lie strictly on opposite sides of it. -/
theorem slices_iff_sOppSide {ℓ : Hyperplane ι} {H : AffineSubspace ℝ (ι → ℝ)} (h : ℓ.IsEquationOf H) (x : Vertex ι)
    (i : ι) : ℓ.Slices x i ↔ H.SOppSide (point x) (point (flipAt i x)) := by
  -- A segment meets `H` exactly when `c` lies between the values of `⟨w, ·⟩` at its ends.
  have meets (u v : ι → ℝ) : H.WOppSide u v ↔ ℓ.c ∈ Set.uIcc (ℓ.w ⬝ᵥ u) (ℓ.w ⬝ᵥ v) := by
    have image : (ℓ.w ⬝ᵥ ·) '' segment ℝ u v = segment ℝ (ℓ.w ⬝ᵥ u) (ℓ.w ⬝ᵥ v) :=
      image_segment ℝ (dotProductEquiv ℝ ι ℓ.w).toAffineMap u v
    simp [← segment_eq_uIcc, ← image, wOppSide_iff_exists_wbtw, mem_segment_iff_wbtw, h _, and_comm]
  rw [SOppSide, meets, h, h, Set.mem_uIcc, Hyperplane.Slices, mul_neg_iff, ℓ.eval_eq_dotProduct, ℓ.eval_eq_dotProduct]
  grind

/-- The two ways of saying that every edge is sliced agree. -/
theorem slicesEveryEdge_iff {ℓ : γ → Hyperplane ι} {H : γ → AffineSubspace ℝ (ι → ℝ)} (h : ∀ g, (ℓ g).IsEquationOf (H g)) :
    SlicesEveryEdge ℓ ↔
      ∀ u v : ι → ℝ, Set.range u ⊆ {0, 1} → Set.range v ⊆ {0, 1} → hammingDist u v = 1 → ∃ g, (H g).SOppSide u v := by
  simp only [SlicesEveryEdge, Sliced, slices_iff_sOppSide (h _), range_subset_iff_exists_point]
  refine ⟨?_, fun every x i => every _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ (hammingDist_point_eq_one.2 ⟨i, rfl⟩)⟩
  rintro every _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ edge
  obtain ⟨i, rfl⟩ := hammingDist_point_eq_one.1 edge
  exact every x i

/-- **Theorem 1.1(a)** for affine subspaces. -/
theorem vertex_on_few_affinely_sliced_edges : VertexOnFewAffinelySlicedEdges := by
  classical
  intro n m H dimension
  choose ℓ equation using fun g => exists_isEquationOf (H := H g) (by rw [dimension, Fintype.card_fin])
  obtain ⟨x, few⟩ := vertex_on_few_sliced_edges n m ℓ
  refine ⟨point x, range_subset_iff_exists_point.2 ⟨x, rfl⟩, ?_⟩
  calc _ ≤ ((fun i => point (flipAt i x)) '' {i | Sliced ℓ x i}).encard := Set.encard_le_encard ?_
    _ ≤ {i | Sliced ℓ x i}.encard := Set.encard_image_le ..
    _ = slicedEdgesAt ℓ x := by rw [slicedEdgesAt, ← Set.encard_coe_eq_coe_finsetCard, coe_filter_univ]
    _ ≤ _ := mod_cast few
  rintro v ⟨vertex, edge, g, opposite⟩
  obtain ⟨y, rfl⟩ := range_subset_iff_exists_point.1 vertex
  obtain ⟨i, rfl⟩ := hammingDist_point_eq_one.1 edge
  exact ⟨i, ⟨g, (slices_iff_sOppSide (equation g) x i).2 opposite⟩, rfl⟩

/-- **Theorem 1.1(b)** for affine subspaces. -/
theorem many_affine_hyperplanes_needed : ManyAffineHyperplanesNeeded := by
  intro n m H hn dimension every
  choose ℓ equation using fun g => exists_isEquationOf (H := H g) (by rw [dimension, Fintype.card_fin]; omega)
  exact many_hyperplanes_needed n m ℓ hn ((slicesEveryEdge_iff equation).2 every)

/-- Its hypotheses can be met, by the `n` subspaces `xᵢ = 1/2`. -/
theorem exists_affine_hyperplanes (n : ℕ) :
    ∃ H : Fin n → AffineSubspace ℝ (Fin n → ℝ), (∀ g, finrank ℝ (H g).direction = n - 1) ∧
      ∀ u v : Fin n → ℝ, Set.range u ⊆ {0, 1} → Set.range v ⊆ {0, 1} → hammingDist u v = 1 → ∃ g, (H g).SOppSide u v := by
  choose H codim equation using fun g : Fin n => (halving g).exists_subspace (by simp [halving])
  exact ⟨H, fun g => Nat.eq_sub_of_add_eq ((codim g).trans (Fintype.card_fin n)),
    (slicesEveryEdge_iff equation).1 halving_slicesEveryEdge⟩

end HypercubeSlicing
