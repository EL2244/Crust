import QuantumOracleQueries.Definitions.ClassicalQueries
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# An algorithm with classical queries cannot cheat

It is a randomized decision tree in the usual sense. `exists_algorithm_of_tree` is the converse for one tree.
-/

noncomputable section
namespace QuantumOracleQueries
open Cryptography (QueryAlg)

/-- An algorithm with `Q` queries is a distribution over decision trees of depth `Q`: its coins can be tossed in advance. -/
theorem ClassicalQueryAlgorithm.exists_trees {X Y Out : Type} [Finite Y] (B : ClassicalQueryAlgorithm X Y Out) :
    ∃ trees : Law (QueryAlg X Y Out), (∀ g ∈ trees.support, g.AtMost B.queries) ∧ ∀ H, B.run H = trees.map (·.run H) := by
  -- The first `j` queries can be put in front of any trees for the remaining `r`.
  have front (j : ℕ) : ∀ (r : ℕ) (rest : List (X × Y) → Law (QueryAlg X Y Out)), (∀ ρ, ∀ g ∈ (rest ρ).support, g.AtMost r) →
      ∃ trees : Law (QueryAlg X Y Out), (∀ g ∈ trees.support, g.AtMost (j + r)) ∧
        ∀ H, ((B.view H j).bind fun ρ => (rest ρ).map (·.run H)) = trees.map (·.run H) := by
    induction j with
    | zero => exact fun r rest shallow => ⟨rest [], by simpa using shallow [], fun _ => rfl⟩
    | succ j ih =>
      intro r rest shallow
      obtain ⟨trees, depth, same⟩ := ih (r + 1)
        (fun ρ => (B.next ρ).bind fun i => (Law.pi fun y => rest (ρ ++ [(i, y)])).map (.ask i)) fun ρ g hg => by
          obtain ⟨i, -, next, mem, rfl⟩ := by simpa using hg
          exact fun y => shallow _ _ (mem y)
      refine ⟨trees, by rwa [Nat.succ_add], fun H => Eq.trans ?_ (same H)⟩
      exact Law.bind_congr (B.view H j) fun ρ => Law.bind_congr (B.next ρ) fun i =>
        (congrArg (Law.map · (QueryAlg.run H)) (Law.pi_map_apply (fun y => rest (ρ ++ [(i, y)])) (H i))).symm
  exact front B.queries 0 (fun ρ => (B.output ρ).map .ret) (by simp)

end QuantumOracleQueries
