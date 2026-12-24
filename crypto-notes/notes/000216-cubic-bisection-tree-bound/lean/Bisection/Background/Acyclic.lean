import Bisection.Statements
import Bisection.Background.Tree

/-! # The graph `tree` is the cubic tree -/

open SimpleGraph

namespace Bisection

/-- A path never turns back, so each of its steps leads away from its end. -/
theorem length_eq_dist_of_isPath {u w : Vertex} {p : tree.Walk u w} (path : p.IsPath) : p.length = tree.dist u w := by
  induction p with
  | nil => simp
  | @cons u v w adj p ih =>
    obtain ⟨rest, new⟩ := (Walk.cons_isPath_iff adj p).1 path
    obtain ⟨j, rfl⟩ := adj_iff_step.1 adj.symm
    have length := ih rest
    cases p with
    | nil => simp
    | cons adj' q =>
      obtain ⟨k, rfl⟩ := adj_iff_step.1 adj'
      have turns : j ≠ k := by rintro rfl; exact new (List.mem_cons_of_mem _ q.start_mem_support)
      have closer := dist_le q
      simp only [Walk.length_cons] at length ⊢
      obtain ⟨i, -, farther⟩ := Vertex.exists_step_towards (v := v) (w := w) (mt Vertex.dist_eq_zero.2 (by omega))
      have := farther j
      have := farther k
      omega

/-- A cycle without its first edge would be a path of length at least two between neighbors. -/
theorem tree_isAcyclic : tree.IsAcyclic := fun v p cycle => by
  cases p with
  | nil => exact absurd cycle.three_le_length (by simp)
  | cons adj q =>
    obtain ⟨path, long⟩ := (Walk.cons_isCycle_iff_two_le_length q adj).1 cycle
    obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
    rw [length_eq_dist_of_isPath path, Vertex.step_dist] at long
    omega

/-- To count neighbors is to count letters. -/
theorem ncard_neighbors (v : Vertex) (P : Vertex → Prop) [DecidablePred P] :
    {u | tree.Adj v u ∧ P u}.ncard = (Finset.univ.filter fun i => P (v.step i)).card := by
  rw [← Finset.card_image_of_injective _ v.step_injective, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [adj_iff_step, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
  grind

theorem tree_is_cubic_tree : TreeIsCubicTree :=
  ⟨⟨tree_connected, tree_isAcyclic⟩, fun v => by simpa [neighborSet] using ncard_neighbors v fun _ => True,
    root.adj_step 0⟩

end Bisection
