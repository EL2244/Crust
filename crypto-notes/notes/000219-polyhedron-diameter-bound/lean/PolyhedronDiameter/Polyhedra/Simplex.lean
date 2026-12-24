import PolyhedronDiameter.Polyhedra.Inequalities

/-!
# The graph of every face is connected

A textbook fact, proved as the paper suggests: for an objective whose unique maximizer is a given vertex, the simplex
method reaches that vertex from any other. Degenerate vertices cause no trouble, since we step along an extreme ray of the
cone of feasible directions and never choose a basis.
-/

namespace PolyhedronDiameter.Inequalities
open Finset SimpleGraph

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype V] {Q : Set E}
  (I : Inequalities Q V) {u e : E} {T : Finset V} {c : E →ₗ[ℝ] ℝ}

/-- From `u`, the direction `e` is feasible, keeps the inequalities `T` tight, and improves the objective `c`. -/
structure Improves (c : E →ₗ[ℝ] ℝ) (u : E) (T : Finset V) (e : E) : Prop where
  subset : T ⊆ I.tight u
  keeps : e ∈ I.along T
  feasible : ∀ x ∈ I.tight u, I.a x e ≤ 0
  better : 0 < c e

theorem exists_tight_ne_zero (hu : u ∈ vertices Q) (he : e ∈ vectorSpan ℝ Q) (ne : e ≠ 0) :
    ∃ x ∈ I.tight u, I.a x e ≠ 0 := by
  by_contra! all
  exact ne ((Submodule.mem_bot ℝ).1 ((I.mem_vertices.1 hu).2 ▸ I.mem_along.2 ⟨he, all⟩))

variable {I}

/-- If there is an improving direction, then there is one along an extreme ray: keep as many inequalities tight as
possible. -/
theorem Improves.exists_ray (hu : u ∈ vertices Q) (improves : I.Improves c u T e) :
    ∃ U e, T ⊆ U ∧ I.Improves c u U e ∧ ∀ f ∈ I.along U, ∃ s : ℝ, f = s • e := by
  classical
  obtain ⟨U, hU, most⟩ := exists_max_image {U | T ⊆ U ∧ ∃ e, I.Improves c u U e} card
    ⟨T, mem_filter.2 ⟨mem_univ _, Subset.rfl, e, improves⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hU most
  obtain ⟨le, e, he⟩ := hU
  -- A direction `g` that does not affect the objective could be added to `e` until one more inequality stays tight.
  have sideways (g) (hg : g ∈ I.along U) (level : c g = 0) (x) (hx : x ∈ I.tight u) : I.a x g ≤ 0 := by
    by_contra! rises
    obtain ⟨s, inside, y, hy, rises, reached⟩ := ratio_test (slack := fun x => -I.a x e) (rate := fun x => I.a x g)
      (fun x hx => neg_nonneg.2 (he.feasible x hx)) ⟨x, hx, rises⟩
    have keeps := I.mem_along.1 (Submodule.add_mem _ he.keeps (Submodule.smul_mem _ s hg))
    have tilted : I.Improves c u (insert y U) (e + s • g) :=
      ⟨insert_subset hy he.subset,
        I.mem_along.2 ⟨keeps.1, (forall_mem_insert _ _ _).2 ⟨by linarith [I.apply_move y e g s], keeps.2⟩⟩,
        fun x hx => by linarith [inside x hx, I.apply_move x e g s], by simpa [level] using he.better⟩
    exact (most _ ⟨le.trans (subset_insert y U), _, tilted⟩).not_gt
      (card_lt_card (ssubset_insert fun old => rises.ne' ((I.mem_along.1 hg).2 y old)))
  refine ⟨U, e, le, he, fun f hf => ⟨c f / c e, by_contra fun ne => ?_⟩⟩
  have hg : f - (c f / c e) • e ∈ I.along U := Submodule.sub_mem _ hf (Submodule.smul_mem _ _ he.keeps)
  have level : c (f - (c f / c e) • e) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he.better.ne', sub_self]
  obtain ⟨x, hx, moves⟩ := I.exists_tight_ne_zero hu (I.mem_along.1 hg).1 (sub_ne_zero.2 ne)
  have back := sideways _ (Submodule.neg_mem _ hg) (by rw [map_neg, level, neg_zero]) x hx
  rw [map_neg, neg_nonpos] at back
  exact moves (le_antisymm (sideways _ hg level x hx) back)

/-- Following such a ray until it is blocked leads along an edge to another vertex. -/
theorem Improves.exists_edge (hu : u ∈ vertices Q) (he : I.Improves c u T e) (ray : ∀ f ∈ I.along T, ∃ s : ℝ, f = s • e)
    (blocked : ∃ x, 0 < I.a x e) : ∃ s : ℝ, 0 < s ∧ u + s • e ∈ vertices Q ∧ IsExposed ℝ Q (segment ℝ u (u + s • e)) := by
  have direction := (I.mem_along.1 he.keeps).1
  have start : u ∈ I.face T := ⟨exposedPoints_subset hu, he.subset⟩
  -- The inequality `x` ends the edge at one side, and `y` at the other.
  obtain ⟨s, pos, inside, x, hx, rises⟩ := I.exists_last_point start.1 direction he.feasible blocked
  obtain ⟨y, hy, moves⟩ := I.exists_tight_ne_zero hu direction (by rintro rfl; simp at rises)
  have falls := (he.feasible y hy).lt_of_ne moves
  refine ⟨s, pos, I.mem_vertices.2 ⟨inside, (Submodule.eq_bot_iff _).2 fun f hf => ?_⟩, ?_⟩
  · obtain ⟨t, rfl⟩ := ray f (I.along_anti (I.tight_move he.subset he.keeps s) hf)
    have : t = 0 := by simpa [rises.ne'] using (I.mem_along.1 hf).2 x hx
    rw [this, zero_smul]
  suffices segment ℝ u (u + s • e) = I.face T from this ▸ I.isExposed_face T
  ext p
  simp only [segment_eq_image', Set.mem_image, add_sub_cancel_left, smul_smul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨smul_smul t s e ▸ I.convex.add_smul_mem start.1 inside ht, I.tight_move he.subset he.keeps _⟩
  · intro hp
    obtain ⟨t, ht⟩ := ray _ (I.sub_mem_along hp start)
    obtain rfl : p = u + t • e := sub_eq_iff_eq_add'.1 ht
    have before := I.valid hp.1 x
    have after := I.valid hp.1 y
    rw [mem_tight] at hx hy
    rw [apply_move] at hx before after
    have nonneg : 0 ≤ t := le_of_mul_le_mul_right (by linarith) (neg_pos.2 falls)
    have le : t ≤ s := le_of_mul_le_mul_right (by linarith) rises
    exact ⟨t / s, ⟨div_nonneg nonneg pos.le, (div_le_one pos).2 le⟩, by rw [div_mul_cancel₀ _ pos.ne']⟩

variable (I)

/-- **A simplex step** toward `v`, for the sum of the inequalities that are tight at `v`. It stays in any face that contains
both vertices. -/
theorem exists_better_neighbor {u v : vertices Q} (hu : T ⊆ I.tight u) (hv : T ⊆ I.tight v) (ne : u ≠ v) :
    ∃ w : vertices Q, (graph Q).Adj u w ∧ T ⊆ I.tight w ∧ (∑ x ∈ I.tight v, I.a x) u < (∑ x ∈ I.tight v, I.a x) w := by
  have uQ := exposedPoints_subset u.2
  have vQ := exposedPoints_subset v.2
  have straight : I.Improves (∑ x ∈ I.tight v, I.a x) u T (v - u) := by
    refine ⟨hu, I.sub_mem_along ⟨vQ, hv⟩ ⟨uQ, hu⟩, fun x hx => ?_, ?_⟩
    · rw [map_sub, I.mem_tight.1 hx, sub_nonpos]
      exact I.valid vQ x
    · rw [map_sub, sub_pos]
      exact I.sum_lt_of_notMem_face ⟨vQ, Subset.rfl⟩ uQ fun same => ne (Subtype.ext (I.eq_vertex v.2 same))
  obtain ⟨U, e, le, he, ray⟩ := straight.exists_ray u.2
  obtain ⟨s, pos, vertex, edge⟩ := he.exists_edge u.2 ray <| by
    by_contra! unblocked
    exact he.better.not_ge ((LinearMap.sum_apply _ _ _).trans_le (sum_nonpos fun x _ => unblocked x))
  have better : (∑ x ∈ I.tight v, I.a x) u < (∑ x ∈ I.tight v, I.a x) (u + s • e) := by
    rw [map_add, map_smul]
    exact lt_add_of_pos_right _ (mul_pos pos he.better)
  exact ⟨⟨_, vertex⟩, ⟨fun same => better.ne (congrArg _ (congrArg Subtype.val same)), .inl edge⟩,
    le.trans (I.tight_move he.subset he.keeps s), better⟩

/-- **Two vertices at which `T` is tight are joined by a walk on which `T` stays tight.** -/
theorem exists_walk {v u : vertices Q} (hv : T ⊆ I.tight v) (hu : T ⊆ I.tight u) :
    ∃ p : (graph Q).Walk v u, ∀ w ∈ p.support, T ⊆ I.tight w.1 := by
  have := I.finite_vertices
  -- The best vertex that is joined to `u` in this way can only be `v`.
  obtain ⟨w, ⟨p, inside⟩, best⟩ := Set.exists_max_image {w | ∃ p : (graph Q).Walk w u, ∀ w ∈ p.support, T ⊆ I.tight w.1}
    (fun w => (∑ x ∈ I.tight v, I.a x) w.1) (Set.toFinite _) ⟨u, .nil, fun w hw => List.mem_singleton.1 hw ▸ hu⟩
  obtain rfl | ne := eq_or_ne w v
  · exact ⟨p, inside⟩
  obtain ⟨w', edge, tight, better⟩ := I.exists_better_neighbor (inside w p.start_mem_support) hv ne
  exact (better.not_ge (best w' ⟨.cons edge.symm p, List.forall_mem_cons.2 ⟨tight, inside⟩⟩)).elim

end PolyhedronDiameter.Inequalities
