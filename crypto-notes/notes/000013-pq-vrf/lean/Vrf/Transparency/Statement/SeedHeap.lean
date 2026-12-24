import Vrf.Vole.Gadget.Statement
import Vrf.Vole.Statement.Trees
/-! # The seed tree as a heap

One seed tree holds the leaves of all groups, interleaved. -/
noncomputable section
namespace Vrf.Batch.AsconBatch
open Classical Common Finset Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Math

/-- The part under node p of a heap with n leaves: p < n has the children 2p and 2p + 1, and n + t is leaf t. -/
def heap {ι : Type} (n : ℕ) (name : ℕ → ι) (p : ℕ) : Tr ℕ ι :=
  if 0 < p ∧ p < n then .node p (heap n name (2 * p)) (heap n name (2 * p + 1)) else .leaf (name (p - n))
termination_by n - p
/-- The leaves in the order of the heap: leaf 0 of every group, then leaf 1 of every group, and so on. -/
def order {τ : ℕ} (n : Fin τ → ℕ) (D : ℕ) : List (Σ i, Idx (n i)) :=
  ((List.range (2 ^ D) ×ˢ List.finRange τ).filter fun p => p.1 < 2 ^ (n p.2 + 1)).map fun p => ⟨p.2, fun t => bit p.1 t⟩
end Vrf.Batch.AsconBatch
