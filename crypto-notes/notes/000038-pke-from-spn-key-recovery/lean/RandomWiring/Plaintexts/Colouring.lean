import RandomWiring.Network.Paths
import Shared.Algebra.Graphs.Basic

/-! # Counting the wires above and below a wire, and colouring a sparse graph -/

namespace RandomWiring
open Finset

/-- A directed graph in which each vertex points to at most `d` others can be coloured with `2 d + 1` colours. -/
theorem colorable_of_outDegree_le {V : Type} [Fintype V] [DecidableEq V] (out : V → Finset V) {d : ℕ}
    (sparse : ∀ v, #(out v) ≤ d) : (SimpleGraph.fromRel fun v v' => v' ∈ out v).Colorable (2 * d + 1) := by
  refine SimpleGraph.colorable_of_degenerate _ fun s nonempty => ?_
  -- In any set, at most `d` vertices point to an average vertex. Such a vertex can be coloured last.
  obtain ⟨v, mem, few⟩ : ∃ v ∈ s, #{v' ∈ s | v ∈ out v'} ≤ d := exists_le_of_sum_le nonempty <|
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun v v' => v ∈ out v').trans_le <|
      sum_le_sum fun v _ => (card_le_card fun _ mem => (mem_filter.1 mem).2).trans (sparse v)
  refine ⟨v, mem, ?_⟩
  calc _ ≤ #(out v ∪ {v' ∈ s | v ∈ out v'}) := card_le_card fun v' => by simp; tauto
    _ ≤ 2 * d := by grw [card_union_le, sparse v, few, two_mul]

namespace Wiring
variable {a h : ℕ} (W : Wiring a h)

open Classical in
/-- The wires that lie `t` levels below `v`. -/
noncomputable def below (t : ℕ) (v : Position a h) : Finset (Position a h) := univ.filter (W.Below t · v)

open Classical in
/-- The wires that lie `t` levels above `u`. -/
noncomputable def above (t : ℕ) (u : Position a h) : Finset (Position a h) := univ.filter (W.Below t u)

variable {W} {t : ℕ} {u v : Position a h}

@[simp] theorem mem_below : u ∈ W.below t v ↔ W.Below t u v := by simp [below]

@[simp] theorem mem_above : v ∈ W.above t u ↔ W.Below t u v := by simp [above]

theorem Below.exists_ofFn (below : W.Below t u v) : ∃ ω : Fin t → Fin a, W.down v (List.ofFn ω) = u := by
  obtain ⟨ω, rfl, rfl⟩ := below
  exact ⟨fun i => ω[i.val], by simp⟩

theorem card_below_le : (W.below t v).card ≤ a ^ t := by
  have sub : W.below t v ⊆ univ.image fun ω : Fin t → Fin a => W.down v (List.ofFn ω) := fun u mem => by
    simpa using (mem_below.1 mem).exists_ofFn
  simpa using (card_le_card sub).trans card_image_le

theorem card_above_le : (W.above t u).card ≤ a ^ t := by
  induction t with
  | zero =>
    refine (card_le_card (t := {u}) fun v mem => ?_).trans (by simp)
    obtain ⟨ω, length, rfl⟩ := mem_above.1 mem
    simp [List.length_eq_zero_iff.1 length]
  | succ t ih =>
    have sub : W.above (t + 1) u ⊆ (W.above t u ×ˢ (univ : Finset (Fin a))).image fun p => ((W.symm p.1).1, p.2) := by
      intro v mem
      obtain ⟨_ | ⟨j, ω⟩, length, ends⟩ := mem_above.1 mem
      · simp at length
      · exact mem_image.2 ⟨(W (v.1, j), v.2),
          mem_product.2 ⟨mem_above.2 ⟨ω, by simpa using length, ends⟩, mem_univ _⟩, by simp⟩
    refine ((card_le_card sub).trans card_image_le).trans ?_
    simpa [pow_succ] using Nat.mul_le_mul_right a ih

end Wiring
end RandomWiring
