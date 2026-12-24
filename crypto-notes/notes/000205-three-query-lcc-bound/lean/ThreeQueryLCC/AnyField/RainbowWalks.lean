import Shared.Algebra.Graphs.Cycles
import ThreeQueryLCC.AnyField.Unavoidable

/-!
# Rainbow walks (Section 11.3)

Fix a vertex `o` of a properly colored graph, and consider the vertices that it reaches by a walk whose edges have
distinct colors from a set `S`. There are two facts. Every edge of color `c` that leaves this set of vertices accounts
for a vertex that is reached with `c` and not without it. And if a vertex is reached with each of two disjoint sets of
colors, then there is a rainbow cycle.
-/

noncomputable section

namespace ThreeQueryLCC.AnyField

open Finset

variable {E K V : Type} [DecidableEq V] [DecidableEq K] (G : Multigraph V E) (color : E → K)

/-- Edges of the same color are disjoint. -/
def IsProper : Prop := ∀ e e' v, color e = color e' → v ∈ G.ends e → v ∈ G.ends e' → e = e'

/-- The ends of the edges in `Z`. -/
def vertices (Z : Finset E) : Finset V := Z.biUnion fun e => {G.tail e, G.head e}

/-- `Z` has at least as many edges as vertices, so that it contains a cycle unless it is empty. This is all that the
argument uses of a cycle. -/
def Cyclic (Z : Finset E) : Prop := #(vertices G Z) ≤ #Z

/-- `Reaches G color H o S v` says that a walk in `H`, whose edges have distinct colors in `S`, leads from `o` to
`v`. -/
inductive Reaches (H : Finset E) (o : V) : Finset K → V → Prop
  | start (S) : Reaches H o S o
  | step {S e u v} : Reaches H o (S.erase (color e)) u → e ∈ H → color e ∈ S → G.ends e = s(u, v) → Reaches H o S v

open Classical in
/-- The paper's `U(S)`. -/
def reached [Fintype V] (H : Finset E) (o : V) (S : Finset K) : Finset V := {v | Reaches G color H o S v}

variable {G color} {H Z : Finset E} {o v : V} {S S' : Finset K}

theorem mem_vertices : v ∈ vertices G Z ↔ ∃ e ∈ Z, v ∈ G.ends e := by simp [vertices, G.mem_ends]

theorem vertices_union [DecidableEq E] (Z Z' : Finset E) : vertices G (Z ∪ Z') = vertices G Z ∪ vertices G Z' :=
  union_biUnion

theorem tail_mem_vertices {e : E} (he : e ∈ Z) : G.tail e ∈ vertices G Z := mem_vertices.2 ⟨e, he, by simp⟩

theorem head_mem_vertices {e : E} (he : e ∈ Z) : G.head e ∈ vertices G Z := mem_vertices.2 ⟨e, he, by simp⟩

/-- A nonempty set with as many edges as vertices does contain a cycle. -/
theorem Cyclic.not_isAcyclic (h : Cyclic G Z) (hZ : Z.Nonempty) : ¬(G.restrict Z).IsAcyclic := fun acyclic => by
  let G' : Multigraph (vertices G Z) Z := ⟨fun e => ⟨_, tail_mem_vertices e.2⟩, fun e => ⟨_, head_mem_vertices e.2⟩⟩
  have := hZ.to_subtype.map G'.tail
  obtain ⟨k, pos, v, e, ends⟩ := G'.exists_hasCycleOfLength (by rwa [Fintype.card_coe, Fintype.card_coe])
  exact acyclic k ⟨pos, v.trans (.subtype _), e, fun i => congrArg (Sym2.map Subtype.val) (ends i)⟩

@[simp] theorem mem_reached [Fintype V] : v ∈ reached G color H o S ↔ Reaches G color H o S v := by simp [reached]

theorem card_reached_pos [Fintype V] (o : V) (S : Finset K) : (0 : ℝ) < #(reached G color H o S) :=
  mod_cast card_pos.2 ⟨o, mem_reached.2 (.start S)⟩

theorem Reaches.mono (h : Reaches G color H o S v) (hS : S ⊆ S') : Reaches G color H o S' v := by
  induction h generalizing S' with
  | start => exact .start _
  | step _ he hc ends ih => exact (ih (erase_subset_erase _ hS)).step he (hS hc) ends

theorem reached_mono [Fintype V] (hS : S ⊆ S') : reached G color H o S ⊆ reached G color H o S' :=
  fun _ h => mem_reached.2 ((mem_reached.1 h).mono hS)

/-- Each edge of color `c` that leaves `U(S)` has an end that is reached with `c` and not without it. -/
theorem card_leaving_le [Fintype V] (proper : IsProper G color) {c : K} {B : Finset E}
    (hB : ∀ e ∈ B, e ∈ H ∧ color e = c ∧ ∃ u ∈ reached G color H o S, ∃ v ∉ reached G color H o S, G.ends e = s(u, v)) :
    #B ≤ #(reached G color H o S) ∧ #B ≤ #(reached G color H o (insert c S) \ reached G color H o (S.erase c)) := by
  have disjoint (U : Finset V) (hU : ∀ e ∈ B, ∃ v ∈ U, v ∈ G.ends e) : #B ≤ #U :=
    card_le_card_of_forall_subsingleton _ hU fun v _ e he e' he' =>
      proper e e' v ((hB e he.1).2.1.trans (hB e' he'.1).2.1.symm) he.2 he'.2
  constructor <;> refine disjoint _ fun e he => ?_ <;> obtain ⟨mem, rfl, u, hu, v, hv, ends⟩ := hB e he
  · exact ⟨u, hu, by simp [ends]⟩
  simp only [mem_sdiff, mem_reached] at hu hv ⊢
  by_cases without : Reaches G color H o (S.erase (color e)) u
  · refine ⟨v, ⟨?_, fun h => hv (h.mono (erase_subset _ _))⟩, by simp [ends]⟩
    exact (without.mono (erase_subset_erase _ (subset_insert _ _))).step mem (mem_insert_self _ _) ends
  · exact ⟨u, ⟨hu.mono (subset_insert _ _), without⟩, by simp [ends]⟩

variable [DecidableEq E]

/-- A rainbow walk has at most one vertex more than it has edges. -/
theorem Reaches.exists_edges (h : Reaches G color H o S v) :
    ∃ Z ⊆ H, Rainbow color Z ∧ (∀ e ∈ Z, color e ∈ S) ∧ v ∈ insert o (vertices G Z) ∧
      #(insert o (vertices G Z)) ≤ #Z + 1 := by
  induction h with
  | start => exact ⟨∅, by simp [vertices, Rainbow]⟩
  | @step S e u v _ he hc ends ih =>
    obtain ⟨Z, hZ, rainbow, colors, hu, card⟩ := ih
    obtain ⟨disjoint, rainbow⟩ := rainbow.union (Z' := {e}) (by simp [Rainbow]) fun f hf f' hf' =>
      mem_singleton.1 hf' ▸ ne_of_mem_erase (colors f hf)
    have edge : vertices G {e} = {u, v} := by ext; simp [mem_vertices, ends, -Multigraph.mem_ends]
    have grow : insert o (vertices G (Z ∪ {e})) = insert v (insert o (vertices G Z)) := by
      rw [vertices_union, edge]; ext w
      simp only [mem_insert, mem_union, mem_singleton] at hu ⊢
      grind
    refine ⟨Z ∪ {e}, union_subset hZ (singleton_subset_iff.2 he), rainbow, fun f hf => ?_,
      by simp only [grow, mem_insert_self], ?_⟩
    · rcases mem_union.1 hf with hf | hf
      exacts [mem_of_mem_erase (colors f hf), mem_singleton.1 hf ▸ hc]
    · rw [grow, card_union_of_disjoint disjoint, card_singleton]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right card 1)

/-- Two rainbow walks with the same ends and no common color contain a rainbow cycle. -/
theorem Reaches.exists_cycle (h : Reaches G color H o S v) (h' : Reaches G color H o S' v) (hS : Disjoint S S')
    (ne : v ≠ o) : ∃ Z ⊆ H, Z.Nonempty ∧ Rainbow color Z ∧ Cyclic G Z := by
  obtain ⟨Z, hZ, rainbow, colors, hv, card⟩ := h.exists_edges
  obtain ⟨Z', hZ', rainbow', colors', hv', card'⟩ := h'.exists_edges
  obtain ⟨disjoint, rainbow⟩ := rainbow.union rainbow' fun e he e' he' eq =>
    disjoint_left.1 hS (colors e he) (eq ▸ colors' e' he')
  obtain ⟨e, he, -⟩ := mem_vertices.1 ((mem_insert.1 hv).resolve_left ne)
  refine ⟨Z ∪ Z', union_subset hZ hZ', ⟨e, mem_union_left _ he⟩, rainbow, ?_⟩
  have shared : 1 < #(insert o (vertices G Z) ∩ insert o (vertices G Z')) :=
    one_lt_card.2 ⟨v, mem_inter.2 ⟨hv, hv'⟩, o, by simp, ne⟩
  have all := card_le_card (union_subset_union (subset_insert o (vertices G Z)) (subset_insert o (vertices G Z')))
  have := card_union_add_card_inter (insert o (vertices G Z)) (insert o (vertices G Z'))
  rw [Cyclic, vertices_union, card_union_of_disjoint disjoint]
  omega

end ThreeQueryLCC.AnyField
