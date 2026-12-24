import Mathlib

/-!
# Connected components as labellings

A lower bound on the number of components of a graph is a labelling that is constant along the edges and has many
values. Two familiar facts are stated here in those terms: a graph has a spanning forest, and gluing two points together
loses at most one component.
-/

noncomputable section

open Finset

namespace OptimalRounds.Sparse

open SimpleGraph in
/-- **A spanning forest.** Each point can choose one neighbour, or itself, so that a labelling that is constant along
the chosen edges is constant along all edges. -/
theorem exists_parent {α : Type} (L : Type) {r : α → α → Prop} (refl : ∀ x, r x x) (symm : ∀ x y, r x y → r y x) :
    ∃ parent : α → α, (∀ x, r x (parent x)) ∧
      ∀ label : α → L, (∀ x, label x = label (parent x)) → ∀ x y, r x y → label x = label y := by
  -- Choose a root in each component.
  let G := fromRel r
  let root (x : α) : α := (G.connectedComponentMk x).out
  have same_root {x y} (edge : r x y) : root x = root y := by
    obtain rfl | ne := eq_or_ne x y
    exacts [rfl, congrArg Quot.out (ConnectedComponent.connectedComponentMk_eq_of_adj ⟨ne, .inl edge⟩)]
  -- The parent is the next point on a shortest walk to the root.
  have closer (x z : α) (reach : G.Reachable x z) : ∃ y, r x y ∧ (x = z ∨ G.dist y z < G.dist x z) := by
    obtain ⟨_ | ⟨edge, rest⟩, shortest⟩ := reach.exists_walk_length_eq_dist
    · exact ⟨x, refl x, .inl rfl⟩
    · exact ⟨_, edge.2.elim id (symm _ _), .inr ((Nat.lt_succ_of_le (dist_le rest)).trans_eq shortest)⟩
  choose parent edge closer using fun x => closer x (root x) (ConnectedComponent.exact (Quot.out_eq _).symm)
  refine ⟨parent, edge, fun label constant x y hxy => ?_⟩
  have at_root (x : α) : label x = label (root x) := by
    induction hn : G.dist x (root x) using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      obtain isRoot | lt := closer x
      · rw [← isRoot]
      · rw [constant x, ih _ (lt.trans_eq hn) (parent x) (by rw [same_root (edge x)]), same_root (edge x)]
  rw [at_root x, at_root y, same_root hxy]

variable {ι E V L : Type} [DecidableEq E] [DecidableEq V] [DecidableEq L]

theorem card_le_card_image_replace (Λ : Finset L) (old new : L) :
    #Λ ≤ #(Λ.image fun l => if l = old then new else l) + 1 := by
  refine le_trans (card_le_card fun l hl => ?_) (card_insert_le old _)
  rw [mem_insert, or_iff_not_imp_left]
  exact fun other => mem_image.2 ⟨l, hl, ite_eq_right other⟩

/-- **Gluing edges at their ends.** Suppose that edges carry labels. Some labels can be merged so that edges with the
same end have the same label, and the number of labels lost is at most the number of edges minus the number of ends. -/
theorem exists_merge (edge : ι → E) (finish : E → V) (label : ι → L)
    (on_edges : ∀ k k', edge k = edge k' → label k = label k') (s : Finset ι) :
    ∃ merge : L → L, (∀ k ∈ s, ∀ k' ∈ s, finish (edge k) = finish (edge k') → merge (label k) = merge (label k')) ∧
      ∀ Λ : Finset L, #Λ + #((s.image edge).image finish) ≤ #(Λ.image merge) + #(s.image edge) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert x s _ ih =>
    obtain ⟨merge, glued, count⟩ := ih
    simp only [forall_mem_insert]
    rw [image_insert]
    by_cases old_edge : edge x ∈ s.image edge
    · obtain ⟨y, hy, same⟩ := mem_image.1 old_edge
      rw [insert_eq_of_mem old_edge, ← on_edges _ _ same, ← same]
      exact ⟨merge, ⟨⟨id, glued y hy⟩, fun k hk => ⟨glued k hk y hy, glued k hk⟩⟩, count⟩
    rw [card_insert_of_notMem old_edge, image_insert]
    by_cases old_end : ∃ y ∈ s, finish (edge y) = finish (edge x)
    · -- A new edge to an old end: merge two labels.
      rw [insert_eq_of_mem (by simpa using old_end)]
      obtain ⟨y, hy, same⟩ := old_end
      refine ⟨(fun l => if l = merge (label x) then merge (label y) else l) ∘ merge, ?_, fun Λ => ?_⟩
      · clear count on_edges old_edge
        grind
      · have := card_le_card_image_replace (Λ.image merge) (merge (label x)) (merge (label y))
        have := count Λ
        rw [← image_image]
        omega
    · -- A new edge to a new end.
      refine ⟨merge, by clear count on_edges old_edge; grind, fun Λ => ?_⟩
      have := card_insert_le (finish (edge x)) ((s.image edge).image finish)
      have := count Λ
      omega

end OptimalRounds.Sparse
