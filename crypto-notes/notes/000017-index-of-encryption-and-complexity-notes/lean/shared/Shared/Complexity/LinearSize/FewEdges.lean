import Mathlib

/-! # Graphs in which small sets span few edges -/

noncomputable section
namespace Complexity
open Finset

/-- Consider the bipartite graph with an edge from `v` to `π i v` for each `i` and `v`. Of the edges at a small set `S` on the left
and a set `T` on the right, at most a fraction `1 / K` join the two sets. -/
def SpansFewEdges {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V] (π : ι → Equiv.Perm V) (K : ℕ) : Prop :=
  ∀ S T : Finset V, 2 * K * #S ≤ Fintype.card V →
    K * #{x : ι × V | x.2 ∈ S ∧ π x.1 x.2 ∈ T} ≤ Fintype.card ι * (#S + #T)

end Complexity
