import Bisection.Background.Tree
import Shared.Algebra.Graphs.Multigraph

/-! # Unrolling a cubic multigraph into the tree

The tree covers each component of a cubic multigraph (`exists_cover`), and the deck transformations act transitively on
the lifts of a vertex (`Cover.exists_deck`). We allow two different covering maps in the second statement, which saves
us from assuming that the graph is connected.

The edge `e` has the two halves `.inl e` and `.inr e`, and `swap` takes each to the other. -/

open Finset Function

namespace Bisection

variable {V E : Type}

/-- The vertex that a half-edge is attached to. -/
def endpoint (G : Multigraph V E) : E ⊕ E → V := Sum.elim G.tail G.head

/-- A covering map from the tree onto a component of `G`. -/
structure Cover (G : Multigraph V E) where
  /-- The image of a vertex. -/
  vertex : Vertex → V
  /-- The image of the half-edge that leaves a vertex along a letter. -/
  half : Vertex → Fin 3 → E ⊕ E
  /-- The two halves of an edge go to the two halves of an edge. -/
  half_step : ∀ v i, half (Vertex.step v i) i = (half v i).swap
  /-- The half-edges at a vertex have different images, ... -/
  injective : ∀ v, Injective (half v)
  /-- ... and these are the half-edges at its image. -/
  exists_half_iff : ∀ v h, (∃ i, half v i = h) ↔ endpoint G h = vertex v

variable {G : Multigraph V E}

/-- In a cubic multigraph, the half-edges at a vertex can be numbered 0, 1, 2. -/
theorem exists_ports [Fintype E] (cubic : G.IsRegularOfDegree 3) (w : V) :
    ∃ port : Fin 3 → E ⊕ E, Injective port ∧ ∀ h, (∃ i, port i = h) ↔ endpoint G h = w := by
  classical
  have three : Fintype.card {h // endpoint G h = w} = 3 := by
    rw [← cubic w, G.degree_eq, Fintype.card_subtype, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
    rfl
  let number := Fintype.equivFinOfCardEq three
  exact ⟨fun i => (number.symm i).1, Subtype.val_injective.comp number.symm.injective,
    fun h => ⟨fun ⟨i, same⟩ => same ▸ (number.symm i).2, fun at_w => ⟨number ⟨h, at_w⟩, by simp⟩⟩⟩

/-- A cubic multigraph can be unrolled from any of its vertices. -/
theorem exists_cover [Fintype E] (cubic : G.IsRegularOfDegree 3) (w : V) : ∃ π : Cover G, π.vertex root = w := by
  choose port injective ports using exists_ports cubic
  choose number port_number using fun h => (ports (endpoint G h) h).2 rfl
  have endpoint_port (v : V) (i : Fin 3) : endpoint G (port v i) = v := (ports v _).1 ⟨i, rfl⟩
  have number_port (v : V) (i : Fin 3) : number (port v i) = i :=
    injective v (by simpa only [endpoint_port] using port_number (port v i))
  -- At a vertex of the tree we are at some vertex `v` of the graph, where the letter `i` stands for the port `r + i`.
  let next (i : Fin 3) : V × Fin 3 → V × Fin 3 := fun (v, r) =>
    (endpoint G (port v (r + i)).swap, number (port v (r + i)).swap - i)
  obtain ⟨g, start, follows⟩ := exists_lift next
    (fun i (v, r) => by simp [next, port_number, endpoint_port, number_port]) root (w, 0)
  refine ⟨⟨fun v => (g v).1, fun v i => port (g v).1 ((g v).2 + i), fun v i => ?_,
    fun v => (injective _).comp (add_right_injective _), fun v h => ?_⟩, congrArg Prod.fst start⟩
  · simp [follows, next, port_number]
  · rw [← ports]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨i - (g v).2, by simpa using hi⟩⟩

namespace Cover

variable (π π' : Cover G) {v v' : Vertex}

theorem endpoint_half (v : Vertex) (i : Fin 3) : endpoint G (π.half v i) = π.vertex v :=
  (π.exists_half_iff v _).1 ⟨i, rfl⟩

theorem vertex_step (v : Vertex) (i : Fin 3) : π.vertex (v.step i) = endpoint G (π.half v i).swap := by
  rw [← half_step, endpoint_half]

/-! ## Edges and distances -/

/-- Each edge at the image of `v` has a lift at `v`. -/
theorem exists_step (h : E ⊕ E) (at_v : endpoint G h = π.vertex v) : ∃ i, π.vertex (v.step i) = endpoint G h.swap := by
  obtain ⟨i, rfl⟩ := (π.exists_half_iff v h).2 at_v
  exact ⟨i, π.vertex_step v i⟩

theorem edist_step_le (v : Vertex) (i : Fin 3) : G.toSimpleGraph.edist (π.vertex v) (π.vertex (v.step i)) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, or_iff_not_imp_right]
  refine fun proper => G.toSimpleGraph_adj.2 ⟨?_, proper⟩
  rw [vertex_step, ← π.endpoint_half v i]
  obtain e | e := π.half v i <;> exact ⟨e, G.ends_eq_iff.2 (by simp [endpoint])⟩

/-- A covering map takes each ball of the tree onto the ball of the same radius in the graph. -/
theorem image_ball (v : Vertex) (R : ℕ) :
    π.vertex '' {u | tree.dist v u ≤ R} = {w | G.toSimpleGraph.edist (π.vertex v) w ≤ R} := by
  have project {u u' : Vertex} (p : tree.Walk u u') : G.toSimpleGraph.edist (π.vertex u) (π.vertex u') ≤ p.length := by
    induction p with
    | nil => simp
    | @cons u _ _ adj p ih =>
      obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
      rw [SimpleGraph.Walk.length_cons, add_comm, Nat.cast_add, Nat.cast_one]
      exact SimpleGraph.edist_triangle.trans (add_le_add (π.edist_step_le u i) ih)
  have lift {w w' : V} (p : G.toSimpleGraph.Walk w w') :
      ∀ u, π.vertex u = w → ∃ u', tree.dist u u' ≤ p.length ∧ π.vertex u' = w' := by
    induction p with
    | nil => exact fun u above => ⟨u, by simp, above⟩
    | @cons _ next _ adj p ih =>
      rintro u rfl
      obtain ⟨i, above⟩ : ∃ i, π.vertex (u.step i) = next := by
        obtain ⟨e, ends⟩ := (G.toSimpleGraph_adj.1 adj).1
        obtain ⟨at_u, rfl⟩ | ⟨rfl, at_u⟩ := G.ends_eq_iff.1 ends
        exacts [π.exists_step (.inl e) at_u, π.exists_step (.inr e) at_u]
      obtain ⟨u', near, above'⟩ := ih _ above
      exact ⟨u', (Vertex.dist_le_step_dist u u' i).trans (Nat.succ_le_succ near), above'⟩
  ext w
  constructor
  · rintro ⟨u, near, rfl⟩
    obtain ⟨p, shortest⟩ := tree_connected.exists_walk_length_eq_dist v u
    exact (project p).trans (Nat.cast_le.2 (shortest.trans_le near))
  · intro near
    obtain ⟨p, short⟩ := SimpleGraph.edist_le_iff.1 near
    obtain ⟨u, near, above⟩ := lift p v rfl
    exact ⟨u, near.trans short, above⟩

/-! ## Deck transformations -/

/-- The map `g` of the tree takes each arc to an arc that has the same image under `π'` as the first has under `π`. -/
def Carries (g : Vertex → Vertex) : Prop := ∀ u i, ∃ j, π'.half (g u) j = π.half u i ∧ g (u.step i) = (g u).step j

/-- Walk from `v` and from `v'` at once, along edges with the same image. -/
theorem exists_carries (same : π'.vertex v' = π.vertex v) : ∃ g, g v = v' ∧ Carries π π' g := by
  let Pairs := {p : Vertex × Vertex // π'.vertex p.2 = π.vertex p.1}
  choose letter matched using fun (p : Pairs) (i : Fin 3) =>
    (π'.exists_half_iff p.1.2 (π.half p.1.1 i)).2 ((π.endpoint_half ..).trans p.2.symm)
  let next (i : Fin 3) (p : Pairs) : Pairs :=
    ⟨(p.1.1.step i, p.1.2.step (letter p i)), by simp only [vertex_step, matched]⟩
  have back (i : Fin 3) (p : Pairs) : letter (next i p) i = letter p i :=
    π'.injective (next i p).1.2 ((matched ..).trans (by simp only [next, half_step, matched]))
  obtain ⟨g, start, follows⟩ := exists_lift next (fun i p => Subtype.ext (Prod.ext (Vertex.step_step ..)
    ((congrArg _ (back i p)).trans (Vertex.step_step ..)))) v ⟨(v, v'), same⟩
  have first : ∀ u, (g u).1.1 = u := v.induction_from (by rw [start]) fun u i ih => by simp only [follows, next, ih]
  exact ⟨fun u => (g u).1.2, by simp only [start],
    fun u i => ⟨letter (g u) i, by rw [matched, first], by simp only [follows, next]⟩⟩

variable {π π'} {g g' : Vertex → Vertex}

theorem Carries.adj (carries : Carries π π' g) {u v : Vertex} (adj : tree.Adj u v) : tree.Adj (g u) (g v) := by
  obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
  obtain ⟨j, -, step⟩ := carries u i
  exact adj_iff_step.2 ⟨j, step⟩

theorem Carries.leftInverse (there : Carries π π' g) (back : Carries π' π g') (start : g' (g v) = v) :
    LeftInverse g' g := by
  refine v.induction_from start fun u i ih => ?_
  obtain ⟨j, matched, step⟩ := there u i
  obtain ⟨k, matched', step'⟩ := back (g u) j
  rw [ih] at matched' step'
  rw [step, step', π.injective u (matched'.trans matched)]

variable (π π') in
/-- An automorphism of the tree takes any lift of a vertex to any other, and agrees with the covering maps. -/
theorem exists_deck (same : π'.vertex v' = π.vertex v) :
    ∃ γ : tree ≃g tree, γ v = v' ∧ ∀ u, π'.vertex (γ u) = π.vertex u := by
  obtain ⟨g, start, there⟩ := exists_carries π π' same
  obtain ⟨g', start', back⟩ := exists_carries π' π same.symm
  have left := there.leftInverse back (v := v) (by rw [start, start'])
  have right := back.leftInverse there (v := v') (by rw [start', start])
  have adj {a b : Vertex} : tree.Adj (g a) (g b) ↔ tree.Adj a b :=
    ⟨fun adj => left a ▸ left b ▸ back.adj adj, there.adj⟩
  refine ⟨⟨⟨g, g', left, right⟩, adj⟩, start, fun u => ?_⟩
  obtain ⟨j, matched, -⟩ := there u 0
  exact (π'.endpoint_half (g u) j).symm.trans (matched ▸ π.endpoint_half u 0)

end Cover

end Bisection
