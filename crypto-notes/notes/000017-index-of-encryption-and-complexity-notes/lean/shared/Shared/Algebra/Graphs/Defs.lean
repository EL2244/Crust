import Mathlib

/-! # Cuts and matchings of simple graphs

Three abbreviations for notions of Mathlib. -/

open Finset

namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

open Classical in
/-- The number of edges between `S` and its complement. The cut is a bisection if `2 * #S = Fintype.card V`. -/
noncomputable def cutSize [Fintype V] (S : Finset V) : ℕ := #(G.interedges S Sᶜ)

/-- `M` is the set of edges of a matching in `G`. -/
def IsMatching (M : Set (Sym2 V)) : Prop := ∃ H : G.Subgraph, H.IsMatching ∧ H.edgeSet = M

/-- `M` is the set of edges of a perfect matching in `G`. -/
def IsPerfectMatching (M : Set (Sym2 V)) : Prop := ∃ H : G.Subgraph, H.IsPerfectMatching ∧ H.edgeSet = M

end SimpleGraph
