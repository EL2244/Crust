import CliqueToHypergraph.Table.Problem
import CliqueToHypergraph.Clique.Subsets

/-!
# A planted table contains a hypergraph with a planted set
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- Keep one tuple for each set of `P` vertices. The hidden set itself is certainly rich. -/
theorem tableSolvable_of_findable {P n s W : ℕ} {θ p : ℝ} (pos : 0 < s) (large : √(√n) ≤ s) (le : s ≤ n)
    (h : Findable n s (withDenseSubhypergraph P θ) W p) : TableSolvable P n s θ W p := by
  obtain ⟨find, small, often⟩ := h
  let tuple (e : Edge P n) : Fin P → Fin n := e.1.orderEmbOfFin e.2
  have lists (e : Edge P n) : univ.image (tuple e) = e.1 := image_orderEmbOfFin_univ _ _
  have injective : Function.Injective tuple := fun e e' same => Subtype.ext (by rw [← lists, same, lists])
  refine ⟨fun x => find fun e => x (tuple e), (small.comp_proj (by fun_prop)).localCirc,
    often.trans (Law.ex_mono_support _ fun S hS => ?_)⟩
  have law : withDenseSubhypergraph P θ S = (plantedTable P θ S).map fun x e => x (tuple e) := by
    rw [withDenseSubhypergraph_eq, plantedTable, planted_map_comp _ _ injective]
    simp [← lists, image_subset_iff]
  rw [law, Law.pr_map]
  refine Law.pr_mono _ fun x found => ?_
  obtain rfl := card_of_mem_uniformSubset le hS
  rw [show marked _ = S from ext fun v => mem_marked.trans (found v)]
  exact ⟨card_pos.1 pos, by rw [inter_self, pow_two]; gcongr⟩

end CliqueToHypergraph
