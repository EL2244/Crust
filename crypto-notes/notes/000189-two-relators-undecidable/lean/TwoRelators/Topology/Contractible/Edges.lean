import TwoRelators.Topology.Cocycles
import TwoRelators.Topology.Contractible.Homotopy

/-!
# Shrinking the vertices and edges

The edges of a complex are arrows in the fundamental groupoid of its realization, under which every triangle commutes. If the
edge-path group is trivial, we can therefore join the vertices to a base point in such a way that the paths of the two ends of
each edge are homotopic through paths that start on the edge. Together these paths shrink the 1-skeleton to the base point.
-/

noncomputable section

namespace TwoRelators.Realization

open AffineMap (lineMap)
open scoped unitInterval

variable {K : FiniteComplex} {s : Finset ℕ} {u v v₀ : ℕ} {x₀ : Point}

/-! ## Paths to the base point -/

/-- `γ` is a path in `K` from the face `s` to the point `x₀`. -/
structure Leads (K : FiniteComplex) (x₀ : Point) (s : Finset ℕ) (γ : C(I, Point)) : Prop where
  inside : ∀ t, γ t ∈ K.realization
  start : γ 0 ∈ simplex s
  finish : γ 1 = x₀

section
variable {x y z : K.realization}

/-- Two points of a face are joined by a path within it. -/
theorem exists_path_in_simplex (hs : s ∈ K.faces) (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) :
    ∃ γ : Path x y, ∀ t, (γ t).val ∈ simplex s :=
  have ⟨γ, hγ⟩ := ((convex_simplex s).isPathConnected ⟨_, hx⟩).joinedIn _ hx _ hy
  ⟨⟨⟨fun t => ⟨γ t, simplex_subset_realization hs (hγ t)⟩, by fun_prop⟩, by simp, by simp⟩, hγ⟩

/-- Any two such paths are homotopic. -/
theorem homotopic_in_simplex (hs : s ∈ K.faces) {γ δ : Path x y} (hγ : ∀ t, (γ t).val ∈ simplex s)
    (hδ : ∀ t, (δ t).val ∈ simplex s) : γ.Homotopic δ :=
  ⟨{ toFun p := ⟨lineMap (γ p.2).val (δ p.2).val p.1.val,
       simplex_subset_realization hs ((convex_simplex s).lineMap_mem (hγ _) (hδ _) p.1.2)⟩
     continuous_toFun := by fun_prop
     map_zero_left := by simp
     map_one_left := by simp
     prop' := by rintro t _ (rfl | rfl) <;> simp }⟩

/-- A path in the realization, as a map to the surrounding space. -/
def trace (γ : Path x y) : C(I, Point) := ⟨fun t => γ t, by fun_prop⟩

/-- If `γ` is homotopic to `e` followed by `δ`, then sliding its starting point along `e` turns it into `δ`. -/
theorem homotopicWith_of_trans {e : Path x y} {γ : Path x z} {δ : Path y z} (he : ∀ t, (e t).val ∈ simplex s)
    (h : γ.Homotopic (e.trans δ)) : (trace γ).HomotopicWith (trace δ) (Leads K z s) := by
  obtain ⟨F⟩ := h
  refine .trans (g := trace (e.trans δ)) ⟨⟨⟨⟨fun p => F p, by fun_prop⟩, by simp [trace], by simp [trace]⟩,
    fun t => ⟨fun _ => Subtype.prop _, by simpa using he 0, by simp⟩⟩⟩ ?_
  refine ⟨⟨⟨⟨fun p => (e.trans δ).extend (p.1 / 2 + (1 - p.1 / 2) * p.2), by fun_prop⟩, by simp [trace], fun τ => ?_⟩,
    fun t => ⟨fun _ => Subtype.prop _, ?_, by simp⟩⟩⟩
  · show ((e.trans δ).extend (1 / 2 + (1 - 1 / 2) * τ)).val = δ τ
    rw [Path.extend_trans_of_half_le _ _ (by linarith [τ.2.1]), ← δ.extend_extends']
    congr 2
    ring
  · show ((e.trans δ).extend (t / 2 + (1 - t / 2) * 0)).val ∈ _
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.2.2])]
    exact he _

end

/-- In a simply connected complex, there are paths from the vertices to the base point that agree along every edge. -/
theorem exists_paths (connected : K.IsConnectedTo v₀) (simply : K.HasTrivialEdgePathGroups) :
    ∃ p : ℕ → C(I, Point), ∀ u v, {u, v} ∈ K.faces → (p u).HomotopicWith (p v) (Leads K (vertex v₀) {u, v}) := by
  have point {v} (hv : {v} ∈ K.faces) : vertex v ∈ K.realization := simplex_subset_realization hv (vertex_mem (by simp))
  let base : K.realization := ⟨_, point connected.base⟩
  obtain ⟨o, ho, other⟩ : ∃ o : ℕ → K.realization,
      (∀ v, {v} ∈ K.faces → (o v).val = vertex v) ∧ ∀ v, {v} ∉ K.faces → o v = base := by
    classical
    exact ⟨fun v => if h : {v} ∈ K.faces then ⟨_, point h⟩ else base, fun v h => by simp [h], fun v h => dite_eq_right h⟩
  have mem {s} (hs : s ∈ K.faces) (v) (hv : v ∈ s) : (o v).val ∈ simplex s := ho v (vertex_mem_faces hs hv) ▸ vertex_mem hv
  choose edge inside using fun u v (h : {u, v} ∈ K.faces) =>
    exists_path_in_simplex h (mem h u (by simp)) (mem h v (by simp))
  have joined (v) : Joined (o v) base := by
    by_cases hv : {v} ∈ K.faces
    · replace hv := connected.reach v hv
      induction hv with
      | refl => rw [show o v₀ = base from Subtype.ext (ho _ connected.base)]
      | tail _ h ih => exact .trans ⟨(edge _ _ h).symm⟩ ih
    · rw [other v hv]
  obtain ⟨q, hq⟩ := simply.exists_cocone (C := FundamentalGroupoid K.realization) (o := fun v => ⟨o v⟩) (base := ⟨base⟩)
    (fun v => ⟦(joined v).somePath⟧) (fun u v h => ⟦edge u v h⟧) fun u v w h huv hvw huw => by
      refine Quotient.sound (homotopic_in_simplex (γ := (edge u v huv).trans (edge v w hvw)) h (fun t => ?_) fun t => ?_)
      on_goal 1 => rw [Path.trans_apply]; split
      all_goals exact simplex_mono (by simp [Finset.insert_subset_iff]) (inside ..)
  choose γ hγ using fun v => Quotient.exists_rep (q v)
  refine ⟨fun v => trace (γ v), fun u v h => homotopicWith_of_trans (z := base) (inside u v h) ?_⟩
  have := hq u v h
  rw [← hγ, ← hγ] at this
  exact Quotient.exact this.symm

/-! ## Putting the families of paths together -/

/-- A map can be replaced on one edge by another that agrees with it at the ends, without changing it where either end has
the coordinate zero. -/
theorem exists_replacement (huv : u ≠ v) (H : C(Point, C(I, Point))) (F : C(ℝ, C(I, Point)))
    (ends : F 0 = H (vertex u) ∧ F 1 = H (vertex v)) :
    ∃ H' : C(Point, C(I, Point)), (∀ x ∈ simplex {u, v}, H' x = F (x v)) ∧ ∀ x, x u = 0 ∨ x v = 0 → H' x = H x := by
  -- Add the difference of the two, and let it fade away from the edge.
  let position (x : Point) : ℝ := x v / max (x u + x v) (1 / 2)
  have : Continuous position := .div₀ (by fun_prop) (by fun_prop) fun x => (lt_max_of_lt_right (by norm_num)).ne'
  refine ⟨⟨fun x => H x + max (2 * (x u + x v) - 1) 0 • (F (position x) - H (lineMap (vertex u) (vertex v) (position x))),
    by fun_prop⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨sum, -, e⟩ := edge_coordinates huv hx
    norm_num [position, sum, e]
  · obtain far | near := le_total (x u + x v) (1 / 2)
    · simp [max_eq_right (show 2 * (x u + x v) - 1 ≤ 0 by linarith)]
    · have : position x = 1 ∨ position x = 0 := hx.imp (fun h => by
        simp only [position, max_eq_left near]
        rw [h, zero_add, div_self (by linarith)]) fun h => by simp [position, h]
      obtain h | h := this <;> simp [h, ends]

/-- `H` gives each point of the faces `S` a path to `x₀`, which starts in a face that contains the point. At the vertices it
gives the paths `p`. -/
structure Shrinks (K : FiniteComplex) (x₀ : Point) (p : ℕ → C(I, Point)) (S : Set (Finset ℕ))
    (H : C(Point, C(I, Point))) : Prop where
  vertices : ∀ v, {v} ∈ K.faces → H (vertex v) = p v
  paths : ∀ x ∈ body S, ∃ s ∈ K.faces, x ∈ simplex s ∧ Leads K x₀ s (H x)

variable {p : ℕ → C(I, Point)} {S : Set (Finset ℕ)} {H : C(Point, C(I, Point))}

/-- To begin with, interpolate linearly between the paths of the vertices. -/
theorem exists_shrinks_empty : ∃ H, Shrinks K x₀ p ∅ H := by
  have finite : {v : ℕ | {v} ∈ K.faces}.Finite := K.finite.preimage Finset.singleton_injective.injOn
  exact ⟨⟨fun x => ∑ v ∈ finite.toFinset, x v • p v, by fun_prop⟩, fun v hv => by simp [Pi.single_apply, hv], by simp [body]⟩

theorem Shrinks.insert_vertex (h : Shrinks K x₀ p S H) (hv : {v} ∈ K.faces) (leads : Leads K x₀ {v} (p v)) :
    Shrinks K x₀ p (insert {v} S) H := by
  refine ⟨h.vertices, fun x hx => ?_⟩
  obtain hx | hx := body_insert .. ▸ hx
  exacts [h.paths x hx, ⟨_, hv, hx, by rwa [eq_vertex hx, h.vertices v hv]⟩]

/-- An edge can be added if the paths of its ends agree along it. -/
theorem Shrinks.insert_edge (h : Shrinks K x₀ p S H) (small : ∀ s ∈ S, s.card ≤ 2) (huv : u ≠ v) (hs : {u, v} ∈ K.faces)
    (agree : (p u).HomotopicWith (p v) (Leads K x₀ {u, v})) : ∃ H', Shrinks K x₀ p (insert {u, v} S) H' := by
  obtain ⟨F⟩ := agree
  obtain ⟨H', new, old⟩ := exists_replacement huv H F.toHomotopy.extend <| by
    rw [h.vertices u (vertex_mem_faces hs (by simp)), h.vertices v (vertex_mem_faces hs (by simp))]
    simp
  refine ⟨H', fun w hw => (old _ ?_).trans (h.vertices w hw), fun x hx => ?_⟩
  · exact (huv.ne_or_ne w).imp (Pi.single_eq_of_ne · _) (Pi.single_eq_of_ne · _)
  by_cases edge : x ∈ simplex {u, v}
  · exact ⟨_, hs, edge, new x edge ▸ F.extendProp _⟩
  replace hx : x ∈ body S := (body_insert .. ▸ hx).resolve_right edge
  have off : x u = 0 ∨ x v = 0 := by
    obtain ⟨s, hs, hx⟩ := hx
    by_contra! both
    obtain rfl : {u, v} = s := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, mem_of_ne_zero hx both.1, mem_of_ne_zero hx both.2])
      (by simpa [huv] using small s hs)
    exact edge hx
  exact old x off ▸ h.paths x hx

/-- Move each point straight to the start of its path, and then follow the path. -/
theorem Shrinks.inessential (h : Shrinks K x₀ p S H) : Inessential K.realization (body S) := by
  choose! face hface mem leads using h.paths
  let stage (t : I) : C(Point, Point) := ⟨fun x => H x t, by fun_prop⟩
  have first : HomotopicIn K.realization (body S) (.id _) (stage 0) := .straight fun x hx =>
    ((convex_simplex _).segment_subset (mem x hx) (leads x hx).start).trans (simplex_subset_realization (hface x hx))
  have second : HomotopicIn K.realization (body S) (stage 0) (stage 1) :=
    ⟨⟨⟨⟨fun q => H q.2 q.1, by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩, fun t x hx => (leads x hx).inside t⟩⟩
  exact ⟨x₀, first.trans (second.congr fun x hx => (leads x hx).finish)⟩

/-- **The 1-skeleton of a simply connected complex is inessential.** -/
theorem inessential_edges (connected : K.IsConnectedTo v₀) (simply : K.HasTrivialEdgePathGroups) :
    Inessential K.realization (body {s ∈ K.faces | s.card ≤ 2}) := by
  obtain ⟨p, hp⟩ := exists_paths connected simply
  suffices ∃ H, Shrinks K (vertex v₀) p {s ∈ K.faces | s.card ≤ 2} H from this.elim fun _ h => h.inessential
  refine (K.finite.sep _).induction_on_subset (motive := fun S _ => ∃ H, Shrinks K (vertex v₀) p S H) _
    exists_shrinks_empty ?_
  rintro s S ⟨hs, small⟩ hS - ⟨H, h⟩
  obtain one | two : s.card = 1 ∨ s.card = 2 := by have := (nonempty_of_mem_faces hs).card_pos; omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 one
    exact ⟨H, h.insert_vertex hs (by simpa using (hp v v (by simpa)).some.prop 0)⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 two
    exact h.insert_edge (fun s hs => (hS hs).2) huv hs (hp u v hs)

end TwoRelators.Realization
