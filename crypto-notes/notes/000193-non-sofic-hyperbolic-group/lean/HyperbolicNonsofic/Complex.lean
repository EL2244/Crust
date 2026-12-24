import HyperbolicNonsofic.Complex.Links
import HyperbolicNonsofic.Complex.ShortRelations
import HyperbolicNonsofic.Statements

/-!
# Section 3: the complex

The description of the vertex groups (Lemma 3.1) shows that edges and triangles are determined by their vertices, and
that `X` is connected. The absence of short relations shows that its links have girths at least 8, 6 and 6 (Lemma 3.3).
What follows from these girths, Proposition 3.4, is in `Metric`, `Curvature` and `Topology`.
-/

namespace HyperbolicNonsofic

open Finset

/-! ## The coset complex (Section 3.2) -/

/-- The complex `X` with its types and orientations. -/
def cosetComplex : TriangleComplex Vertex where
  type := Vertex.type
  Tri a b c := ∃ g i, a = vertex g (i - 1) ∧ b = vertex g i ∧ c = vertex g (i + 1)
  tri_rotate := by
    rintro _ _ _ ⟨g, i, rfl, rfl, rfl⟩
    exact ⟨g, i + 1, congrArg _ (by omega), rfl, congrArg _ (by omega)⟩
  type_succ := by
    rintro _ _ _ ⟨g, i, rfl, rfl, -⟩
    simp only [type_vertex]
    omega
  exists_tri v := by
    obtain ⟨⟨g, i⟩, rfl⟩ := vertex_surjective v
    exact ⟨_, _, g, i + 1, congrArg (vertex g) (by omega : i = i + 1 - 1), rfl, rfl⟩

theorem triangle_eq (g : G) (i : Fin 3) : triangle g = {vertex g (i - 1), vertex g i, vertex g (i + 1)} := by
  ext v
  fin_cases i <;> simp [triangle] <;> tauto

theorem mem_triangle {g : G} {v : Vertex} : v ∈ triangle g ↔ vertex g v.type = v := by
  refine ⟨fun h => ?_, fun h => by simp [triangle_eq g v.type, h]⟩
  simp only [triangle, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem cosetComplex_toSimplicial : cosetComplex.toSimplicial = X := by
  ext s
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨_, _, _, ⟨g, i, rfl, rfl, rfl⟩, h⟩
    exact ⟨g, triangle_eq g i ▸ h⟩
  · exact fun ⟨g, h⟩ => ⟨_, _, _, ⟨g, 1, rfl, rfl, rfl⟩, h⟩

theorem skeleton_X : X.skeleton = cosetComplex.graph := by
  rw [← cosetComplex_toSimplicial, TriangleComplex.skeleton_toSimplicial]

theorem edge_surjective : (Function.uncurry edge).Surjective := by rintro ⟨i, ⟨g⟩⟩; exact ⟨(g, i), rfl⟩

/-- An edge is determined by its ends. -/
theorem edge_eq_edge_iff_ends {g h : G} {i j : Fin 3} :
    edge g i = edge h j ↔ vertex g (i - 1) = vertex h (j - 1) ∧ vertex g i = vertex h j := by
  obtain rfl | ne := eq_or_ne i j
  · rw [vertex_eq_vertex_iff, vertex_eq_vertex_iff, ← Subgroup.mem_inf, vertexGroup_inf]
    simp [edge, QuotientGroup.eq]
  · exact iff_of_false (fun e => ne (congrArg Edge.type e)) fun e => ne (congrArg Vertex.type e.2)

/-- The vertex from which an edge runs. -/
noncomputable def Edge.start (e : Edge) : Vertex := vertex e.coset.out (e.type - 1)

/-- The vertex to which it runs. -/
noncomputable def Edge.stop (e : Edge) : Vertex := vertex e.coset.out e.type

theorem start_stop (g : G) (i : Fin 3) : (edge g i).start = vertex g (i - 1) ∧ (edge g i).stop = vertex g i :=
  edge_eq_edge_iff_ends.1 (congrArg (Edge.mk i) (Quotient.out_eq _))

/-- A triangle is determined by its vertices, since they determine its edges. -/
theorem triangle_injective : triangle.Injective := fun g h e => by
  have same (i) : vertex g i = vertex h i := (mem_triangle (v := vertex h i)).1 (e ▸ mem_triangle.2 rfl)
  have step (i) : ∃ t, h = g * u i t := edge_eq_edge_iff.1 (edge_eq_edge_iff_ends.2 ⟨same _, same _⟩)
  obtain ⟨t, rfl⟩ := step 0
  obtain ⟨s, hs⟩ := step 1
  obtain rfl : t = 0 := by simpa using congrArg (·.x 0) hs
  simp

theorem cochain_triangle (I : Finset K) (g : G) : cochain I (triangle g) = φ I g := by
  simp only [cochain, triangle_injective.eq_iff, exists_eq_left']
  generalize φ I g = a
  revert a
  decide

theorem triangles_X : X.triangles = Set.range triangle := by
  ext s
  rw [← cosetComplex_toSimplicial, TriangleComplex.mem_triangles_toSimplicial]
  constructor
  · rintro ⟨_, _, _, ⟨g, i, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨g, triangle_eq g i⟩
  · exact fun ⟨g, e⟩ => ⟨_, _, _, ⟨g, 1, rfl, rfl, rfl⟩, e.symm⟩

theorem card_triangles_X : X.triangles.ncard = 2 ^ 112 := by
  rw [triangles_X, Set.ncard_range_of_injective triangle_injective, Nat.card_eq_fintype_card, card_G]

/-- `X` is connected, because the edge groups generate `G`. -/
theorem connected_X : X.skeleton.Connected := by
  have within (g i j) : X.skeleton.Reachable (vertex g i) (vertex g j) := by
    by_cases e : vertex g i = vertex g j
    · rw [e]
    · exact SimpleGraph.Adj.reachable ⟨e, .inl ⟨by simp, g, by simp [insert_subset_iff, mem_triangle]⟩⟩
  let moves : Subgroup G :=
    { carrier := {h | ∀ g, X.skeleton.Reachable (vertex g 0) (vertex (g * h) 0)}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {a b} ha hb g => (ha g).trans (mul_assoc g a b ▸ hb (g * a))
      inv_mem' := fun {a} ha g => by simpa using (ha (g * a⁻¹)).symm }
  have all : ∀ h, h ∈ moves := edgeGroups_generate (H := moves) fun i t g =>
    (within g 0 i).trans (by simpa using within (g * u i t) i 0)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨vertex 1 0, fun v => ?_⟩
  obtain ⟨⟨g, i⟩, rfl⟩ := vertex_surjective v
  exact (one_mul g ▸ all g 1).trans (within g 0 i)

theorem dimension_X : X.HasDimension 2 :=
  have := connected_X.nonempty
  cosetComplex_toSimplicial ▸ TriangleComplex.hasDimension_toSimplicial

theorem choices_exist : ChoicesExist := by
  obtain ⟨I, -, hI⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := 2 ^ 15) (by simp [card_K])
  exact ⟨⟨I, hI⟩, connected_X.exists_isTree_le⟩

/-! ## Negative curvature (Section 3.3) -/

/-- The triangle `g` is the edge `ab` of the link of `v`. -/
structure IsLinkEdge (v a b : Vertex) (g : G) : Prop where
  apex : vertex g v.type = v
  left : vertex g (v.type + 1) = a
  right : vertex g (v.type - 1) = b

namespace IsLinkEdge

variable {v a a' b b' : Vertex} {g g' : G}

theorem exists_of_tri (h : cosetComplex.Tri v a b) : ∃ g, IsLinkEdge v a b g := by
  obtain ⟨g, i, rfl, rfl, rfl⟩ := h.rotate.rotate
  exact ⟨g, rfl, rfl, rfl⟩

/-- Edges of the link that share their right end differ by an element of the first edge group at `v`. -/
theorem step_left (h : IsLinkEdge v a b g) (h' : IsLinkEdge v a' b g') :
    ∃ t, g' = g * u v.type t ∧ (t = 0 → a = a') := by
  obtain ⟨t, e⟩ := edge_eq_edge_iff.1 <|
    edge_eq_edge_iff_ends.2 ⟨h.right.trans h'.right.symm, h.apex.trans h'.apex.symm⟩
  exact ⟨t, e, fun zero => by simp [← h.left, ← h'.left, e, zero]⟩

/-- Edges of the link that share their left end differ by an element of the second. -/
theorem step_right (h : IsLinkEdge v a b g) (h' : IsLinkEdge v a b' g') :
    ∃ s, g' = g * u (v.type + 1) s ∧ (s = 0 → b = b') := by
  obtain ⟨s, e⟩ := edge_eq_edge_iff.1 <| edge_eq_edge_iff_ends.2
    ⟨by rw [show v.type + 1 - 1 = v.type by omega, h.apex, h'.apex], h.left.trans h'.left.symm⟩
  exact ⟨s, e, fun zero => by simp [← h.right, ← h'.right, e, zero]⟩

end IsLinkEdge

/-- A cycle in a link, walked edge by edge, gives a relation between the two edge groups at the vertex. -/
theorem cosetComplex_negativelyCurved : cosetComplex.NegativelyCurved := by
  choose g hg using @IsLinkEdge.exists_of_tri
  constructor
  · intro v a₁ a₂ b₁ b₂ h₁ h₂ h₃ h₄
    obtain ⟨t₁, e₁, ht₁⟩ := (hg h₁).step_left (hg h₂)
    obtain ⟨s₁, e₂, hs₁⟩ := (hg h₂).step_right (hg h₃)
    obtain ⟨t₂, e₃, -⟩ := (hg h₃).step_left (hg h₄)
    obtain ⟨s₂, e₄, -⟩ := (hg h₄).step_right (hg h₁)
    have relation : u v.type t₁ * u (v.type + 1) s₁ * u v.type t₂ * u (v.type + 1) s₂ = 1 := by
      simpa only [e₃, e₂, e₁, mul_assoc, left_eq_mul] using e₄
    exact (no_square_relation relation).imp ht₁ hs₁
  · intro v (type : v.type = 0) a₁ a₂ a₃ b₁ b₂ b₃ h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨t₁, e₁, -⟩ := (hg h₁).step_left (hg h₂)
    obtain ⟨s₁, e₂, -⟩ := (hg h₂).step_right (hg h₃)
    obtain ⟨t₂, e₃, ht₂⟩ := (hg h₃).step_left (hg h₄)
    obtain ⟨s₂, e₄, hs₂⟩ := (hg h₄).step_right (hg h₅)
    obtain ⟨t₃, e₅, ht₃⟩ := (hg h₅).step_left (hg h₆)
    obtain ⟨s₃, e₆, -⟩ := (hg h₆).step_right (hg h₁)
    have relation : u 0 t₁ * u 1 s₁ * u 0 t₂ * u 1 s₂ * u 0 t₃ * u 1 s₃ = 1 := by
      simpa only [e₅, e₄, e₃, e₂, e₁, type, zero_add, mul_assoc, left_eq_mul] using e₆
    have := (no_hexagon_relation relation).imp ht₂ (Or.imp ht₃ hs₂)
    tauto

/-- **Lemma 3.3.** -/
theorem link_girths : LinkGirths := fun v => cosetComplex_toSimplicial ▸ cosetComplex_negativelyCurved.le_egirth v

end HyperbolicNonsofic
