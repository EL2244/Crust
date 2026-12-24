import MonotoneMatching.Definitions

/-!
# Pigeons and holes

Permutations `π i` of `P`, one for each color `i`, describe a regular bipartite multigraph. Its edge `(p, i)` has the color
`i` and joins the pigeon `p` to the hole `π i p`. Its vertices are called nodes: `.inl p` is a pigeon and `.inr h` is a hole.
-/

namespace MonotoneMatching

open Finset Equiv

variable {A P : Type}

/-- The other end of the edge of color `i` at a node. -/
def nb (π : A → Perm P) : P ⊕ P → A → P ⊕ P
  | .inl p, i => .inr (π i p)
  | .inr h, i => .inl ((π i).symm h)

/-- Every set of at most a ninth of the nodes of one side has three times as many neighbors. -/
structure Expands [Fintype A] [Fintype P] [DecidableEq P] (π : A → Perm P) : Prop where
  pigeons : ∀ T : Finset P, 9 * #T ≤ Fintype.card P → 3 * #T ≤ #(T.biUnion fun p => univ.image fun i => π i p)
  holes : ∀ T : Finset P, 9 * #T ≤ Fintype.card P → 3 * #T ≤ #(T.biUnion fun h => univ.image fun i => (π i).symm h)

/-- Each node `u` selects its edge of color `z u`, except that the closed hole `h₀` selects none. An edge is violated if it is
selected at only one end. -/
def Violates (π : A → Perm P) (h₀ : P) (z : P ⊕ P → A) (e : P × A) : Prop :=
  ¬(z (.inl e.1) = e.2 ↔ π e.2 e.1 ≠ h₀ ∧ z (.inr (π e.2 e.1)) = e.2)

/-- Each node is replaced by a copy of `T` on either side. A left and a right vertex are adjacent if their nodes are equal or
adjacent. -/
def blowUp (π : A → Perm P) (T : Type) : BipartiteGraph ((P ⊕ P) × T) := {e | e.1.1 = e.2.1 ∨ ∃ i, nb π e.1.1 i = e.2.1}

end MonotoneMatching
