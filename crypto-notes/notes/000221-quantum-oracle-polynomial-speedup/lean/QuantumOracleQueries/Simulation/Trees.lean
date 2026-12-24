import QuantumOracleQueries.Definitions.ClassicalQueries
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-! # A decision tree is an algorithm with classical queries -/

noncomputable section
namespace QuantumOracleQueries
open Cryptography (QueryAlg)

variable {X Y β Out : Type}

/-- The subtree that one answer leads to. A leaf stays where it is. -/
def subtree : QueryAlg X Y β → Y → QueryAlg X Y β
  | .ret b, _ => .ret b
  | .ask _ next, y => next y

/-- The query at the root. A leaf asks anything. -/
def rootQuery [Nonempty X] : QueryAlg X Y β → X
  | .ret _ => Classical.ofNonempty
  | .ask i _ => i

/-- An algorithm with `D` queries can follow a tree of depth `D`, and then draw its output according to the leaf. -/
theorem exists_algorithm_of_tree [Nonempty X] [Nonempty Y] {g : QueryAlg X Y β} {D : ℕ} (depth : g.AtMost D)
    (finish : β → Law Out) : ∃ B : ClassicalQueryAlgorithm X Y Out, B.queries = D ∧ ∀ H, B.run H = finish (g.run H) := by
  let node (ρ : List (X × Y)) := ρ.foldl (fun g p => subtree g p.2) g
  let B : ClassicalQueryAlgorithm X Y Out :=
    ⟨D, fun ρ => .pure (rootQuery (node ρ)), fun ρ => finish ((node ρ).run Classical.ofNonempty)⟩
  refine ⟨B, rfl, fun H => ?_⟩
  have follows (j : ℕ) : ∀ ρ ∈ (B.view H j).support, (node ρ).run H = g.run H ∧ (node ρ).AtMost (D - j) := by
    induction j with
    | zero => simpa [ClassicalQueryAlgorithm.view, node] using depth
    | succ j ih =>
      intro _ seen
      obtain ⟨ρ, before, seen⟩ := Law.mem_support_bind.1 seen
      obtain rfl : _ = ρ ++ [(rootQuery (node ρ), H (rootQuery (node ρ)))] := by simpa [B] using seen
      obtain ⟨same, shallow⟩ := ih ρ before
      rw [show node (ρ ++ [_]) = subtree (node ρ) (H (rootQuery (node ρ))) from List.foldl_append, ← same, Nat.sub_succ]
      generalize node ρ = tree, D - j = left at shallow
      cases tree <;> cases left <;> simp_all [subtree, rootQuery]
  refine (Law.bind_congr_support _ fun ρ seen => congrArg finish ?_).trans (Law.bind_const _ _)
  obtain ⟨same, leaf⟩ := follows D ρ seen
  rw [← same]
  generalize node ρ = tree at leaf
  cases tree <;> simp_all

end QuantumOracleQueries
