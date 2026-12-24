import Bisection.Background.Tree

/-! # Free stars and pairs

Two adjacent clusters of different colors must not both be selected, so one of them gives way. A red vertex gives way
to a blue star next to it. A blue vertex gives way to a red cluster next to it, unless it lies in a star. (So a blue
pair that overlaps a star can be free here and not in the paper.) A cluster is *free* if none of its vertices gives way.
Being free depends only on the colors nearby, and automorphisms preserve it. -/

namespace Bisection

variable {c c' : Vertex → Bool} {γ : tree ≃g tree} {K K' : Set Vertex} {u v w : Vertex} {r s : ℕ}

/-- The vertex `v` is the center of a star. -/
def IsCenter (c : Vertex → Bool) (v : Vertex) : Prop := ∀ u, tree.Adj v u → c u = c v ∧ IsBoundary c u

/-- The vertex `v` lies in a star. -/
def InStar (c : Vertex → Bool) (v : Vertex) : Prop := ∃ w, IsCenter c w ∧ v ∈ starAt w

/-- The vertex `v` lies in a star or a pair. -/
def InCluster (c : Vertex → Bool) (v : Vertex) : Prop := ∃ K, IsCluster c K ∧ v ∈ K

/-- The clusters that contain `u` give way to a cluster of the other color next to `u`. -/
def GivesWay (c : Vertex → Bool) (u : Vertex) : Prop :=
  ∃ v, tree.Adj u v ∧ c v ≠ c u ∧ if c u then InStar c v else InCluster c v ∧ ¬InStar c u

/-- A free star or pair. -/
def IsFree (c : Vertex → Bool) (K : Set Vertex) : Prop := IsCluster c K ∧ ∀ u ∈ K, ¬GivesWay c u

/-- The colorings in which `K` is a free cluster of the color `b`. -/
def freeOfColor (b : Bool) (K : Set Vertex) : Set (Vertex → Bool) := {c | IsFree c K ∧ ∀ v ∈ K, c v = b}

/-- No edge joins free clusters of different colors. -/
theorem IsFree.same_color (hK : IsFree c K) (hK' : IsFree c K') (hu : u ∈ K) (hv : v ∈ K') (adj : tree.Adj u v) :
    c u = c v := by
  by_contra differ
  have first := fun h => hK.2 u hu ⟨v, adj, Ne.symm differ, h⟩
  have second := fun h => hK'.2 v hv ⟨u, adj.symm, differ, h⟩
  have : InCluster c u := ⟨K, hK.1, hu⟩
  have : InCluster c v := ⟨K', hK'.1, hv⟩
  cases hu : c u <;> cases hv : c v <;> simp_all

/-! ## The shape of a cluster -/

theorem self_mem_starAt (v : Vertex) : v ∈ starAt v := .inl rfl

theorem mem_starAt_comm : u ∈ starAt v ↔ v ∈ starAt u := or_congr eq_comm (tree.adj_comm v u)

theorem dist_le_of_mem_starAt (h : u ∈ starAt v) : tree.dist v u ≤ 1 := by
  rcases h with rfl | adj
  · simp
  · exact (tree.dist_eq_one_iff_adj.2 adj).le

theorem ncard_starAt (v : Vertex) : (starAt v).ncard = 4 := by
  have : starAt v = (insert v (Finset.univ.image v.step) : Finset Vertex) := by
    ext u
    simp [starAt, adj_iff_step, eq_comm]
  rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [v.step_ne]),
    Finset.card_image_of_injective _ v.step_injective]
  rfl

theorem image_starAt (γ : tree ≃g tree) (v : Vertex) : γ '' starAt v = starAt (γ v) := by
  rw [starAt, starAt, Set.image_insert_eq, γ.image_neighborSet]

theorem IsCluster.same_color (h : IsCluster c K) (hu : u ∈ K) (hv : v ∈ K) : c u = c v := by
  cases h with
  | pair _ same => rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [same]
  | @star w center =>
    have (x) (hx : x ∈ starAt w) : c x = c w := hx.elim (congrArg c) fun adj => (center x adj).1
    rw [this u hu, this v hv]

theorem IsCluster.dist_le (h : IsCluster c K) (hu : u ∈ K) (hv : v ∈ K) : tree.dist u v ≤ 2 := by
  obtain ⟨w, sub⟩ : ∃ w, K ⊆ starAt w := by
    cases h with
    | @pair w _ adj => exact ⟨w, by rintro x (rfl | rfl); exacts [.inl rfl, .inr adj]⟩
    | star => exact ⟨_, subset_rfl⟩
  exact (u.dist_triangle w v).trans
    (Nat.add_le_add (dist_le_of_mem_starAt (mem_starAt_comm.1 (sub hu))) (dist_le_of_mem_starAt (sub hv)))

/-- A vertex of a cluster has a neighbor of its own color that is a boundary vertex or the center of a star. -/
theorem InCluster.exists_neighbor (h : InCluster c u) :
    ∃ v, tree.Adj u v ∧ c v = c u ∧ (IsBoundary c v ∨ IsCenter c v) := by
  obtain ⟨_, ⟨adj, same, hu, hv⟩ | center, rfl | other⟩ := h
  · exact ⟨_, adj, same.symm, .inl hv⟩
  · exact other ▸ ⟨_, adj.symm, same, .inl hu⟩
  · exact ⟨_, u.adj_step 0, (center _ (u.adj_step 0)).imp_right .inl⟩
  · exact ⟨_, other.symm, (center u other).1.symm, .inr center⟩

/-! ## Locality and symmetry

Both are proved at once: each notion passes from one coloring to another that looks the same nearby. -/

/-- Within distance `r` of `v`, the automorphism `γ` carries the coloring `c` to `c'`. -/
def Agrees (γ : tree ≃g tree) (c c' : Vertex → Bool) (v : Vertex) (r : ℕ) : Prop :=
  ∀ w, tree.dist v w ≤ r → c' (γ w) = c w

namespace Agrees

theorem color (h : Agrees γ c c' v r) : c' (γ v) = c v := h v (by simp)

theorem near (h : Agrees γ c c' v r) (hw : tree.dist v w + s ≤ r) : Agrees γ c c' w s :=
  fun x hx => h x (by have := v.dist_triangle w x; omega)

theorem of_mem_starAt (h : Agrees γ c c' v r) (hw : w ∈ starAt v) (less : s < r := by omega) : Agrees γ c c' w s :=
  h.near (by have := dist_le_of_mem_starAt hw; omega)

theorem symm (h : Agrees γ c c' v r) : Agrees γ.symm c' c (γ v) r := fun w hw => by
  obtain ⟨w, rfl⟩ := γ.surjective w
  rw [γ.symm_apply_apply, h w (by rwa [Vertex.dist_map] at hw)]

end Agrees

theorem IsBoundary.map (h : IsBoundary c v) (same : Agrees γ c c' v 1) : IsBoundary c' (γ v) := by
  have key (u) : tree.Adj (γ v) (γ u) ∧ c' (γ u) ≠ c' (γ v) ↔ tree.Adj v u ∧ c u ≠ c v := by
    rw [γ.map_rel_iff, same.color]
    exact and_congr_right fun adj => by rw [same u (dist_le_of_mem_starAt (.inr adj))]
  obtain ⟨u, hu, unique⟩ := h
  exact ⟨γ u, (key u).2 hu, γ.surjective.forall.2 fun w hw => congrArg γ (unique w ((key w).1 hw))⟩

theorem IsCenter.map (h : IsCenter c v) (same : ∀ u ∈ starAt v, Agrees γ c c' u 1) : IsCenter c' (γ v) := by
  refine γ.surjective.forall.2 fun u adj => ?_
  replace adj : tree.Adj v u := γ.map_rel_iff.1 adj
  rw [(same u (.inr adj)).color, (same v (.inl rfl)).color]
  exact ⟨(h u adj).1, (h u adj).2.map (same u (.inr adj))⟩

theorem IsCluster.map (h : IsCluster c K) (same : ∀ u ∈ K, Agrees γ c c' u 1) : IsCluster c' (γ '' K) := by
  cases h with
  | @pair u v adj color hu hv =>
    have atU := same u (.inl rfl)
    have atV := same v (.inr rfl)
    rw [Set.image_pair]
    exact .pair (γ.map_rel_iff.2 adj) (by rw [atU.color, atV.color, color]) (hu.map atU) (hv.map atV)
  | star center => exact image_starAt γ _ ▸ .star (IsCenter.map center same)

theorem InStar.map (h : InStar c v) (same : Agrees γ c c' v 3) : InStar c' (γ v) := by
  obtain ⟨w, center, hv⟩ := h
  have atCenter : Agrees γ c c' w 2 := same.of_mem_starAt (mem_starAt_comm.1 hv)
  exact ⟨γ w, center.map fun u hu => atCenter.of_mem_starAt hu, image_starAt γ w ▸ Set.mem_image_of_mem γ hv⟩

theorem InCluster.map (h : InCluster c v) (same : Agrees γ c c' v 3) : InCluster c' (γ v) := by
  obtain ⟨K, hK, hv⟩ := h
  exact ⟨γ '' K, hK.map fun u hu => same.near (Nat.succ_le_succ (hK.dist_le hv hu)), Set.mem_image_of_mem γ hv⟩

theorem GivesWay.map (h : GivesWay c u) (same : Agrees γ c c' u 4) : GivesWay c' (γ u) := by
  obtain ⟨v, adj, differ, reason⟩ := h
  have atU : Agrees γ c c' u 3 := same.of_mem_starAt (.inl rfl)
  have atV : Agrees γ c c' v 3 := same.of_mem_starAt (.inr adj)
  refine ⟨γ v, γ.map_rel_iff.2 adj, by rwa [atU.color, atV.color], ?_⟩
  rw [atU.color]
  split_ifs at reason ⊢
  · exact reason.map atV
  · exact ⟨reason.1.map atV, fun h => reason.2 (γ.symm_apply_apply u ▸ h.map atU.symm)⟩

theorem IsFree.map (h : IsFree c K) (same : ∀ u ∈ K, Agrees γ c c' u 4) : IsFree c' (γ '' K) := by
  refine ⟨h.1.map fun u hu => (same u hu).of_mem_starAt (.inl rfl), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ givesWay
  exact h.2 u hu (γ.symm_apply_apply u ▸ givesWay.map (same u hu).symm)

/-- Being free commutes with the automorphisms of the tree. -/
theorem isFree_comp_iff (γ : tree ≃g tree) : IsFree (c ∘ γ) K ↔ IsFree c (γ '' K) := by
  refine ⟨fun h => h.map fun _ _ _ _ => rfl, fun h => ?_⟩
  simpa [Set.image_image] using h.map (γ := γ.symm) (c' := c ∘ γ) fun _ _ _ _ => by simp

/-- The free clusters that contain `v` depend only on the colors within distance 6 of `v`. -/
theorem dependsOn_isFree (hv : v ∈ K) : DependsOn (IsFree · K) {w | tree.dist v w ≤ 6} := by
  have key {c c'} (same : Agrees .refl c c' v 6) (h : IsFree c K) : IsFree c' K :=
    K.image_id ▸ h.map fun u hu => same.near (Nat.add_le_add_right (h.1.dist_le hv hu) 4)
  exact fun c c' same => propext ⟨key fun w hw => (same w hw).symm, key same⟩

end Bisection
