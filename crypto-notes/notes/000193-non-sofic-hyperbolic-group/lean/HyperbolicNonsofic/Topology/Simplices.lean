import HyperbolicNonsofic.Definitions

/-!
# The points of a simplicial complex

A point is a system of nonnegative weights, with sum 1, on the vertices of a face.
-/

namespace AbstractSimplicialComplex

open Finset

variable {V : Type} [DecidableEq V] {X : AbstractSimplicialComplex V} {s t : Finset V} {p : V → ℝ} {u v : V}

theorem pair_mem (hs : s ∈ X.faces) (hu : u ∈ s) (hv : v ∈ s) : {u, v} ∈ X.faces :=
  X.isRelLowerSet_faces.mem_of_le hs (insert_subset hu (singleton_subset_iff.2 hv)) (insert_nonempty ..)

/-- The closed simplex with the vertices `s`. -/
def simplex (s : Finset V) : Set (V → ℝ) := convexHull ℝ ((Pi.single · 1) '' (s : Set V))

theorem convex_simplex (s : Finset V) : Convex ℝ (simplex s) := convex_convexHull ..

theorem single_mem_simplex (h : v ∈ s) : Pi.single v 1 ∈ simplex s := subset_convexHull ℝ _ ⟨v, h, rfl⟩

theorem simplex_mono (h : s ⊆ t) : simplex s ⊆ simplex t := convexHull_mono (Set.image_mono h)

theorem simplex_subset (hs : s ∈ X.faces) : simplex s ⊆ X.realization := Set.subset_biUnion_of_mem (u := simplex) hs

variable (X) in
/-- A vertex, as a point of the space. -/
def vertexPoint (v : V) : X.realization :=
  ⟨Pi.single v 1, simplex_subset (X.singleton_mem v) (single_mem_simplex (mem_singleton_self v))⟩

theorem sum_smul_single (zero : ∀ v ∉ s, p v = 0) : ∑ v ∈ s, p v • (Pi.single v 1 : V → ℝ) = p := by
  ext w
  simp +contextual [Pi.single_apply, zero]

theorem mem_simplex : p ∈ simplex s ↔ (∀ v, 0 ≤ p v) ∧ ∑ v ∈ s, p v = 1 ∧ ∀ v ∉ s, p v = 0 := by
  refine ⟨fun h => convexHull_min (t := {p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v ∈ s, p v = 1 ∧ ∀ v ∉ s, p v = 0})
    ?_ ?_ h, ?_⟩
  · rintro _ ⟨v, hv : v ∈ s, rfl⟩
    exact ⟨(Pi.single_nonneg (α := fun _ => ℝ)).2 zero_le_one, by simp [hv],
      fun w hw => Pi.single_eq_of_ne (by grind) _⟩
  · rintro p ⟨p₀, p₁, p₂⟩ q ⟨q₀, q₁, q₂⟩ a b ha hb sum
    exact ⟨fun v => add_nonneg (mul_nonneg ha (p₀ v)) (mul_nonneg hb (q₀ v)),
      by simp [sum_add_distrib, ← mul_sum, p₁, q₁, sum], fun v hv => by simp [p₂ v hv, q₂ v hv]⟩
  · rintro ⟨nonneg, sum, zero⟩
    exact sum_smul_single zero ▸ (convex_simplex s).sum_mem (fun v _ => nonneg v) sum fun _ => single_mem_simplex

/-- Weights can be carried along a map that is injective on the face. -/
theorem mem_simplex_congr {W : Type} [DecidableEq W] {f : V → W} {q : W → ℝ} (injOn : Set.InjOn f s)
    (same : ∀ v ∈ s, q (f v) = p v) (hp : ∀ v ∉ s, p v = 0) (hq : ∀ w ∉ s.image f, q w = 0) :
    p ∈ simplex s ↔ q ∈ simplex (s.image f) := by
  rw [mem_simplex, mem_simplex, sum_image injOn, sum_congr rfl same]
  refine and_congr ⟨fun h w => ?_, fun h v => ?_⟩ (and_congr_right' (iff_of_true hp hq))
  · obtain hw | hw := em (w ∈ s.image f)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact same v hv ▸ h v
    · exact (hq w hw).ge
  · exact (em (v ∈ s)).elim (fun hv => same v hv ▸ h _) fun hv => (hp v hv).ge

theorem isCompact_simplex (s : Finset V) : IsCompact (simplex s) := (s.finite_toSet.image _).isCompact_convexHull ℝ

theorem mem_realization : p ∈ X.realization ↔ ∃ s ∈ X.faces, p ∈ simplex s := by simp [realization, simplex]

theorem realization_subset_stdSimplex [Fintype V] : X.realization ⊆ stdSimplex ℝ V :=
  Set.iUnion₂_subset fun _ _ =>
    convexHull_min (Set.image_subset_iff.2 fun v _ => single_mem_stdSimplex ℝ v) (convex_stdSimplex ℝ V)

theorem mem_of_weight_ne_zero (hp : p ∈ simplex s) (hv : p v ≠ 0) : v ∈ s :=
  not_imp_comm.1 ((mem_simplex.1 hp).2.2 v) hv

theorem exists_weight_ne_zero (p : X.realization) : ∃ v, p.1 v ≠ 0 := by
  obtain ⟨s, -, hp⟩ := mem_realization.1 p.2
  exact (exists_ne_zero_of_sum_ne_zero ((mem_simplex.1 hp).2.1.trans_ne one_ne_zero)).imp fun _ => And.right

theorem pair_mem_of_weight_ne_zero (p : X.realization) (hu : p.1 u ≠ 0) (hv : p.1 v ≠ 0) : {u, v} ∈ X.faces :=
  let ⟨_, hs, hp⟩ := mem_realization.1 p.2
  pair_mem hs (mem_of_weight_ne_zero hp hu) (mem_of_weight_ne_zero hp hv)

theorem continuous_weight (v : V) : Continuous fun p : X.realization => p.1 v :=
  (continuous_apply v).comp continuous_subtype_val

/-- The points that give weight to `v` form an open set, the open star of `v`. -/
theorem eventually_weight_ne_zero {p : X.realization} (h : p.1 v ≠ 0) : ∀ᶠ q in nhds p, q.1 v ≠ 0 :=
  (continuous_weight v).continuousAt.eventually_ne h

end AbstractSimplicialComplex
