import HyperbolicNonsofic.Curvature.TriangleComplex

/-!
# Skeleton and links of a complex of triangles

A dictionary between a `TriangleComplex` and its underlying simplicial complex. It ends by showing that
`NegativelyCurved` gives the links girths at least 8, 6 and 6.
-/

namespace HyperbolicNonsofic

open Finset AbstractSimplicialComplex

variable {V : Type} [DecidableEq V] {Y : TriangleComplex V} {u v w a b c : V}

theorem coboundary_three (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (β : Finset V → ZMod 2) :
    coboundary β {a, b, c} = β {a, b} + β {b, c} + β {c, a} := by
  rw [coboundary, sum_insert (by simp [hab, hac]), sum_pair hbc, add_assoc, add_comm (β {a, b}), add_assoc]
  congr 2
  · ext; simp; grind
  all_goals congr 1; ext; simp; grind

namespace TriangleComplex

theorem Tri.card_eq_three (h : Y.Tri u v w) : #{u, v, w} = 3 :=
  Finset.card_eq_three.2 ⟨u, v, w, h.arc₁₂.ne, h.arc₃₁.ne.symm, h.arc₂₃.ne, rfl⟩

theorem mem_triangles_toSimplicial {s : Finset V} :
    s ∈ Y.toSimplicial.triangles ↔ ∃ u v w, Y.Tri u v w ∧ s = {u, v, w} :=
  ⟨fun ⟨⟨_, u, v, w, h, hs⟩, card⟩ => ⟨u, v, w, h, eq_of_subset_of_card_le hs (by rw [card, h.card_eq_three])⟩,
    fun ⟨u, v, w, h, e⟩ => e ▸ ⟨h.insert_mem_faces subset_rfl, h.card_eq_three⟩⟩

theorem hasDimension_toSimplicial [Nonempty V] : Y.toSimplicial.HasDimension 2 := by
  obtain ⟨v, w, h⟩ := Y.exists_tri (Classical.arbitrary V)
  refine ⟨⟨_, h.insert_mem_faces subset_rfl, h.card_eq_three⟩, ?_⟩
  rintro _ ⟨s, ⟨-, _, _, _, h, hs⟩, rfl⟩
  exact (card_le_card hs).trans h.card_eq_three.le

theorem pair_mem_faces : {u, v} ∈ Y.toSimplicial.faces ↔ u = v ∨ Y.Arc u v ∨ Y.Arc v u := by
  constructor
  · rintro ⟨-, a, b, c, h, sub⟩
    have := h.arc₁₂
    have := h.arc₂₃
    have := h.arc₃₁
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at sub
    grind
  · rintro (rfl | ⟨w, h⟩ | ⟨w, h⟩)
    exacts [by simpa using Y.toSimplicial.singleton_mem u, h.insert_mem_faces (by grind), h.insert_mem_faces (by grind)]

theorem skeleton_toSimplicial : Y.toSimplicial.skeleton = Y.graph := by
  ext a b
  simp only [skeleton, SimpleGraph.fromRel_adj, pair_mem_faces, graph]
  grind [Arc.ne]

theorem triple_mem_triangles : {v, a, b} ∈ Y.toSimplicial.triangles ↔ Y.Tri v a b ∨ Y.Tri v b a := by
  refine mem_triangles_toSimplicial.trans ⟨fun ⟨x, y, z, h, e⟩ => ?_, ?_⟩
  · have hs : {x, y, z} ⊆ ({v, a, b} : Finset V) := e.ge
    have := h.rotate; have := h.rotate.rotate; have := h.arc₁₂.ne; have := h.arc₂₃.ne; have := h.arc₃₁.ne
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hs
    obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl, rfl | rfl | rfl⟩ := hs <;> tauto
  · rintro (h | h)
    exacts [⟨_, _, _, h, rfl⟩, ⟨_, _, _, h, by rw [pair_comm]⟩]

theorem link_toSimplicial : Y.toSimplicial.link v = .fromRel (Y.Tri v) := by
  ext a b
  simp only [link, SimpleGraph.fromRel_adj, triple_mem_triangles]
  tauto

omit [DecidableEq V] in
/-- A link is bipartite, so without squares it has no cycle shorter than 6, and without hexagons either it has none
shorter than 8. -/
theorem NoSquareAt.le_length (square : Y.NoSquareAt v) {p : (SimpleGraph.fromRel (Y.Tri v)).Walk w w} (hp : p.IsCycle) :
    6 ≤ p.length ∧ (Y.NoHexagonAt v → 8 ≤ p.length) := by
  have alternate {a b} (adj : (SimpleGraph.fromRel (Y.Tri v)).Adj a b) :
      Y.Tri v a b ∧ Y.Arc v a ∧ ¬ Y.Arc v b ∨ Y.Tri v b a ∧ ¬ Y.Arc v a ∧ Y.Arc v b :=
    adj.2.imp (fun h => ⟨h, h.arc₁₂, h.arc₃₁.asymm⟩) fun h => ⟨h, h.arc₃₁.asymm, h.arc₁₂⟩
  have step (i) (hi : i < p.length) := alternate (p.adj_getVert_succ hi)
  have closed : p.getVert p.length = p.getVert 0 := by simp
  have long := hp.three_le_length
  have nodup := hp.support_nodup
  rw [p.support_eq_map_getVert] at nodup
  generalize p.getVert = f, p.length = n at *
  clear alternate hp p
  obtain _ | short := le_or_gt 8 n
  · omega
  simp only [NoSquareAt, NoHexagonAt] at square ⊢
  interval_cases n <;> simp [List.range_succ] at nodup <;>
    simp only [Nat.forall_lt_succ_right, Nat.reduceAdd, closed] at step <;> grind (splits := 40)

theorem NegativelyCurved.le_egirth (h : Y.NegativelyCurved) (v : V) :
    6 ≤ (Y.toSimplicial.link v).egirth ∧ (Y.type v = 0 → 8 ≤ (Y.toSimplicial.link v).egirth) := by
  rw [link_toSimplicial, SimpleGraph.le_egirth, SimpleGraph.le_egirth]
  exact ⟨fun _ _ hp => mod_cast ((h.nonpositive v).le_length hp).1,
    fun e _ _ hp => mod_cast ((h.nonpositive v).le_length hp).2 (h.no_hexagon v e)⟩

end HyperbolicNonsofic.TriangleComplex
