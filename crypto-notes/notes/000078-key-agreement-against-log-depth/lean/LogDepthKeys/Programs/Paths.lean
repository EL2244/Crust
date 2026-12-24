import LogDepthKeys.Programs.Basic

/-!
# Programs as graphs

In the paper a program is a graph on the nodes `0, …, N`, with a label on the edge from `i` to `j` for all `i < j`. Up
to a polynomial in the size, that is the same as `HasProgram`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {X : Type} {S : Set (X → F2)} {N N' : ℕ} {f : X → F2} {label : ℕ → ℕ → X → F2} {node : ℕ → X → F2}

/-- For `j ≤ N`, `node j` is the sum, over all paths from 0 to `j`, of the product of the labels. -/
structure IsPathSum (label : ℕ → ℕ → X → F2) (N : ℕ) (node : ℕ → X → F2) : Prop where
  zero : ∀ x, node 0 x = 1
  succ : ∀ j < N, ∀ x, node (j + 1) x = ∑ i ∈ range (j + 1), node i x * label i (j + 1) x

/-- The recurrence, as a sum over a row of a matrix. -/
theorem IsPathSum.sum_fin (h : IsPathSum label N node) {j m : ℕ} (hN : j < N) (hm : j < m) (x : X) :
    (∑ i : Fin m, if i.val ≤ j then node i x * label i (j + 1) x else 0) = node (j + 1) x := by
  have earlier : range (j + 1) = {i ∈ range m | i ≤ j} := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h.succ j hN, earlier, sum_filter, sum_range]

/-- A graph whose labels are values of programs is a program. -/
theorem IsPathSum.hasProgram (h : IsPathSum label N node) (labels : ∀ i j, HasProgram S N' (label i j)) :
    HasProgram S (N * (N * N')) (node N) := by
  suffices ∀ t ≤ N, ∃ V, Nodes S (t * (N * N')) V ∧ ∀ j ∈ range (t + 1), node j ∈ V from
    (this N le_rfl).imp fun _ h => ⟨h.1, h.2 N (by simp)⟩
  intro t ht
  induction t with
  | zero =>
    obtain ⟨V, nodes, mem⟩ := (HasProgram.const (S := S) (N := 0 * (N * N')) 1).congr h.zero
    exact ⟨V, nodes, by simpa using mem⟩
  | succ t ih =>
    obtain ⟨V, nodes, old⟩ := ih (by omega)
    obtain ⟨V', nodes', le, new⟩ := nodes.layer (range (t + 1)) old fun i => labels i (t + 1)
    refine ⟨V', nodes'.mono ?_, fun j hj => ?_⟩
    · rw [card_range, Nat.succ_mul t (N * N')]
      gcongr
    · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hj)
      · exact le (old j (mem_range.2 hj))
      · rw [funext (h.succ t ht)]
        exact fun_sum_mem new

/-- One more node, with the labels `edge` on the edges into it. -/
theorem IsPathSum.append (h : IsPathSum label N node) (labels : ∀ i j, HasDepth S 0 (label i j)) {edge : ℕ → X → F2}
    (edges : ∀ i, HasDepth S 0 (edge i)) :
    ∃ label' node', (∀ i j, HasDepth S 0 (label' i j)) ∧ IsPathSum label' (N + 1) node' ∧
      (∀ i ∈ range (N + 1), node' i = node i) ∧ ∀ x, node' (N + 1) x = ∑ i ∈ range (N + 1), node i x * edge i x := by
  refine ⟨fun i j => if j ≤ N then label i j else edge i,
    fun j => if j ≤ N then node j else fun x => ∑ i ∈ range (N + 1), node i x * edge i x, fun i j => ?_,
    ⟨by simpa using h.zero, fun j hj x => ?_⟩, fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hi)), by simp⟩
  · dsimp only
    split_ifs
    exacts [labels i j, edges i]
  · have old {i} (hi : i ∈ range (j + 1)) : i ≤ N := by have := mem_range.1 hi; omega
    by_cases inner : j + 1 ≤ N
    · simp only [ite_eq_left inner]
      exact (h.succ j inner x).trans (sum_congr rfl fun i hi => by rw [ite_eq_left (old hi)])
    · obtain rfl : j = N := by omega
      simp only [ite_eq_right inner]
      exact sum_congr rfl fun i hi => by rw [ite_eq_left (old hi)]

/-- The nodes can be numbered in the order in which they were added. -/
theorem Nodes.exists_paths {V : Submodule F2 (X → F2)} (h : Nodes S N V) :
    ∃ label node, (∀ i j, HasDepth S 0 (label i j)) ∧ IsPathSum label N node ∧
      ∀ f ∈ V, ∃ c : ℕ → F2, ∀ x, f x = ∑ i ∈ range (N + 1), node i x * c i := by
  induction h with
  | start =>
    refine ⟨0, 1, fun _ _ => .const 0, ⟨fun _ => rfl, by simp⟩, fun f hf => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact ⟨fun _ => c, by simp⟩
  | @step N V g s _ hg hs ih =>
    obtain ⟨label, node, labels, paths, spans⟩ := ih
    obtain ⟨c, hc⟩ := spans g hg
    obtain ⟨label', node', labels', paths', old, new⟩ := paths.append labels fun i => hs.const_mul (c i)
    refine ⟨label', node', labels', paths', fun f hf => ?_⟩
    obtain ⟨v, hv, _, hw, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨b, hb⟩ := spans v hv
    refine ⟨Function.update b (N + 1) a, fun x => ?_⟩
    rw [sum_range_succ _ (N + 1), new, Function.update_self, Pi.add_apply, hb]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [old i hi, Function.update_of_ne (mem_range.1 hi).ne]
    · simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_comm a, hc, sum_mul, mul_assoc]

/-- A program with `N` inner nodes is a graph on the nodes `0, …, N + 1`. -/
theorem HasProgram.exists_paths (h : HasProgram S N f) :
    ∃ label node, (∀ i j, HasDepth S 0 (label i j)) ∧ IsPathSum label (N + 1) node ∧ node (N + 1) = f := by
  obtain ⟨V, nodes, hf⟩ := h
  obtain ⟨label, node, labels, paths, spans⟩ := nodes.exists_paths
  obtain ⟨c, hc⟩ := spans f hf
  obtain ⟨label', node', labels', paths', -, new⟩ := paths.append labels fun i => .const (c i)
  exact ⟨label', node', labels', paths', funext fun x => (new x).trans (hc x).symm⟩

end LogDepthKeys
