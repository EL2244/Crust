import MonotoneMatching.LogSpace.Compile
import MonotoneMatching.Definitions

/-!
# Languages and graphs in logarithmic space

What the calculus computes is computed by a Turing machine in the sense of the shared library.
-/

namespace MonotoneMatching

open Complexity

/-- A language whose membership is in the calculus is decided by a Turing machine in logarithmic space. -/
theorem LogPred.mem_logSpace {L : Lang} (h : LogPred 0 fun e => e.input ∈ L) : L ∈ LOGSPACE := by
  obtain ⟨M, c, hM⟩ :=
    exists_logSpace_machine (n := fun _ => 1) (p := fun x _ => x ∈ L) (.const 1) (by logspace) (fun b => [b]) []
  exact ⟨M, c, hM⟩

open Classical in
/-- The bit number `i` of an adjacency matrix is in the row `i / n` and the column `i % n`. -/
theorem adjacencyBits_eq {n : ℕ} {X : BipartiteGraph (Fin n)} {Adj : ℕ → ℕ → Prop} (h : ∀ u w : Fin n, (u, w) ∈ X ↔ Adj u w) :
    adjacencyBits X = (List.range (n * n)).map fun i => decide (Adj (i / n) (i % n)) := by
  have rows (m : ℕ) : ((List.range m).flatMap fun u => (List.range n).map fun w => decide (Adj u w)) =
      (List.range (n * m)).map fun i => decide (Adj (i / n) (i % n)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.flatMap_singleton,
        List.map_map, List.append_cancel_left_eq]
      refine List.map_congr_left fun w hw => ?_
      rw [List.mem_range] at hw
      simp [Nat.mul_add_div (Nat.zero_lt_of_lt hw), Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]
  rw [← rows, ← List.map_coe_finRange_eq_range]
  simp only [adjacencyBits, List.flatMap_map, List.map_map, Function.comp_def, h]

/-- Whether `u` and `w` are adjacent in `Γ n` is decided from `n`, `u` and `w` in logarithmic space. -/
def LogAdjacency (Γ : ∀ n, BipartiteGraph (Fin n)) : Prop :=
  ∃ Adj : ℕ → ℕ → ℕ → Prop, (∀ n (u w : Fin n), (u, w) ∈ Γ n ↔ Adj n u w) ∧
    ∀ k n u w, LogFun k n → LogFun k u → LogFun k w → LogPred k fun e => Adj (n e) (u e) (w e)

theorem length_encode_nat (n : ℕ) : (encode n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 2) ih

theorem encode_bits (l : List Bool) : encode l = (l.flatMap fun b => true :: encode b) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.append_assoc, ← ih]; rfl

/-- A machine that is given `n` in unary goes through all pairs of vertices, and prints the adjacency matrix. -/
theorem LogAdjacency.logSpace {Γ : ∀ n, BipartiteGraph (Fin n)} (h : LogAdjacency Γ) :
    LogSpace fun n : ℕ => adjacencyBits (Γ n) := by
  obtain ⟨Adj, same, hAdj⟩ := h
  obtain ⟨M, c, hM⟩ := exists_logSpace_machine (n := fun x => x.length / 2 * (x.length / 2))
    (p := fun x i => Adj (x.length / 2) (i / (x.length / 2)) (i % (x.length / 2))) (by logspace) (by logspace)
    (fun b => true :: encode b) [false]
  choose time prints using fun n : ℕ => (hM (encode n)).1
  refine ⟨M, time, c, fun n => ?_, fun n => (hM (encode n)).2⟩
  have half : (encode n).length / 2 = n := by rw [length_encode_nat]; omega
  have := prints n
  rw [half] at this
  simpa only [encode_bits, adjacencyBits_eq (same n), List.flatMap_map] using this

end MonotoneMatching
