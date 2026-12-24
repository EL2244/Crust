import AverageThreeSum.Graphs.Planted
import AverageThreeSum.Method.Solvers
import AverageThreeSum.Models.Implements

/-!
# The cost of listing cliques with the solver (Lemma 7.7)

The solver's graphs have `n = N ^ ι` vertices in each part, and it has the cost `N ^ s`. This is at least the size of a
graph, so disguising and redrawing are free, and only the number of calls counts.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter
open MerklePuzzles.Hypergraph (clique)
set_option synthInstance.maxSize 2000

variable [Scale] [Model] {k : ℕ} [Fact (2 ≤ k)] {n : ℕ → ℕ} [Param n] [∀ N, NeZero (n N)] {ι s x : ℝ} {good : Set ℕ}

/-- A solver that finds the planted clique solves search with a target. -/
theorem SolverAt.searchesCliques {P : ℕ → ℕ} [Param P] [∀ N, NeZero (P N)]
    (h : SolverAt good (fun N => plantedRecovery (cliqueWeight (ZMod (P N)) k (n N))) s x) (size : Grows n ι)
    (reads : 2 * ι ≤ s) : Searches good (fun N => positionOf (clique k (n N))) (fun N => ZMod (P N)) s x := by
  obtain ⟨A, T, callable, param, grows, succeeds⟩ := h
  have := size.nonneg
  have {X : ℕ → Type} [∀ N, Stored (X N)] : Local fun N (_ : X N) => (default : Pair k) := .const _
  have graph : Fast s fun N (p : GraphTable k (n N) (ZMod (P N)) × ZMod (P N)) (t : Pair k) (u v : Fin (n N)) =>
    p.1 (t, u.val, v.val) - onOnePair p.2 t u v := Fast.of_local (by unfold onOnePair; locality)
  have call := callable.prints (X := fun N => Weighted k (Fin (n N)) (ZMod (P N))) (J := fun N => Fin k → Fin (n N))
  have cost : Prints s fun N => subtractingTarget (A N) :=
    (call.comp graph).image fun N _ j part => ((j part).val : ZMod (n N))
  exact ⟨.infer, _, T, cost, param, grows, succeeds.mono fun N succeeds mem =>
    (succeeds mem).trans (mul_le_mul_of_nonneg_left (subtractingTarget_lists _) (Nat.cast_nonneg _))⟩

variable {q d : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Param d] [Small d]

theorem prints_askDisguised [size : Grows n ι] (reads : 2 * ι ≤ s)
    {A : ∀ N, GraphTable k (n N) (Fin (d N) → ZMod (q N)) × (Fin (d N) → ZMod (q N)) → Law (Set (Fin k → ZMod (n N)))}
    (cost : Prints s A) : Prints s fun N => askDisguised (clique k (n N)) (A N) := by
  have := size.nonneg
  have := (Hypergraph.isLocal_clique k n).place
  have question : Fast s fun N
      (p : GraphTable k (n N) (Fin (d N) → ZMod (q N)) × (Fin k → ZMod (n N)) × (Pair k → Fin (d N) → ZMod (q N))) =>
      (disguised (clique k (n N)) p.2.1 p.2.2 p.1, ∑ t, p.2.2 t) :=
    Fast.of_local (by unfold disguised; locality)
  exact Prints.draw ((cost.comp question).image fun _ p j => j - p.2.1)

theorem prints_afterRedrawing [size : Grows n ι] (reads : 2 * ι ≤ s) (m : ℕ → ℕ) [Param m] [∀ N, NeZero (m N)]
    {A : ∀ N, GraphTable k (n N) (Fin (d N) → ZMod (q N)) → Law (Set (Fin k → ZMod (n N)))} (cost : Prints s A) :
    Prints s fun N => afterRedrawing (m N) (A N) := by
  have := size.nonneg
  have graph : Fast s fun N (p : GraphTable k (n N) (Fin (d N) → ZMod (q N)) × Lots k (n N) (m N) ×
      GraphTable k (n N) (Fin (d N) → ZMod (q N))) => redrawn p.2.1 p.1 p.2.2 :=
    Fast.of_local (by unfold redrawn Kept; locality)
  exact Prints.draw (cost.comp graph)

/-- **Lemma 7.7.** About `p ^ (-(k + 1))` calls to the solver list all the cliques of weight zero in a uniform graph. -/
theorem Searches.listsCliques
    (h : Searches good (fun N => positionOf (clique k (n N))) (fun N => Fin (d N) → ZMod (q N)) s x)
    (size : Grows n ι) (reads : 2 * ι ≤ s) :
    ListsZeros good (fun N => clique k (n N)) (fun N => Fin (d N) → ZMod (q N)) (s + (k + 1) * x) := by
  obtain ⟨-, A, T, cost, _, chance, succeeds⟩ := h
  have := size.nonneg
  have := chance.nonneg
  -- A vertex is selected with probability `1 / m`, which is about `p / log² N`.
  obtain ⟨m, _, _, _, enough⟩ : ∃ m, Param m ∧ (∀ N, NeZero (m N)) ∧ Grows m x ∧ ∀ N, repetitions N * T N ≤ m N :=
    ⟨fun N => repetitions N * T N + 1, inferInstance, inferInstance, .infer, fun _ => Nat.le_succ _⟩
  have runs : Count (fun N => Fin (m N ^ (k + 1))) ((k + 1) * x) := .infer
  have := runs.grows.nonneg
  have inputs : Fast (s + (k + 1) * x)
    fun N (W : GraphTable k (n N) (Fin (d N) → ZMod (q N))) (_ : Fin (m N ^ (k + 1))) => W := Fast.of_local
  refine ⟨.infer, _, _, .each inputs (prints_afterRedrawing reads m (prints_askDisguised reads cost)), negligible_exp,
    succeeds.mono fun N succeeds mem => cliques_miss (A N) ?_⟩
  have pos := pos_of_mul_pos_right (one_pos.trans_le (succeeds mem)) (T N).cast_nonneg
  have enough : (repetitions N * T N : ℝ) ≤ m N := by exact_mod_cast enough N
  grw [← enough, mul_assoc, ← succeeds mem, mul_one]

end AverageThreeSum
