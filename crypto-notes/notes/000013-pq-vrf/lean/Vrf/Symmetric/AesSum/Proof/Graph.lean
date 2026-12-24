import Common.Tools.Law
/-! # Edges between blocks: cuts, cycles, trees and sums over forests (definitions) -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common
variable {X : Type}

/-- Every set that the edges do not leave holds both blocks or neither. -/
def Joined (L : List (X × X)) (u w : X) : Prop := ∀ s : X → Prop, (∀ e ∈ L, s e.1 ↔ s e.2) → (s u ↔ s w)
/-- The number of blocks in the component of u. -/
def size [Fintype X] (L : List (X × X)) (u : X) : ℕ := (Finset.univ.filter (Joined L u)).card
/-- No edge joins two blocks that the earlier edges (the tail) join already. -/
def Forest : List (X × X) → Prop | [] => True | e :: L => ¬ Joined L e.1 e.2 ∧ Forest L
/-- The number of pairs of blocks that share a component of a forest. -/
def pairs [Fintype X] : List (X × X) → ℕ | [] => 0 | e :: L => size L e.1 * size L e.2 + pairs L
/-- Equal blocks, where c and c' count as one. -/
def Near (c c' u w : X) : Prop := u = w ∨ (u = c ∧ w = c') ∨ (u = c' ∧ w = c)
/-- A walk from u to w along the listed edges, each in either direction. -/
def Chain (c c' : X) : X → List (X × X) → X → Prop
  | u, [], w => Near c c' u w
  | u, e :: l, w => (Near c c' u e.1 ∧ Chain c c' e.2 l w) ∨ (Near c c' u e.2 ∧ Chain c c' e.1 l w)
/-- The first edge closes a walk along the others. -/
def Cycle (c c' : X) {t : ℕ} (e : Fin (t + 1) → X × X) : Prop := Chain c c' (e 0).2 (List.ofFn (Fin.tail e)) (e 0).1
/-- The edges of a tree in breadth-first order: edge i joins the new block v (i + 1) to the earlier block v (p i). -/
def Tree {t : ℕ} (e : Fin t → X × X) : Prop := ∃ (v : Fin (t + 1) → X) (p : Fin t → Fin (t + 1)), Monotone p ∧
  ∀ i, e i = (v (p i), v i.succ) ∨ e i = (v i.succ, v (p i))
/-- The map f has the listed sum on each edge. -/
def Solves [Add X] (L : List ((X × X) × X)) (f : X → X) : Prop := ∀ r ∈ L, f r.1.1 + f r.1.2 = r.2
/-- The sums force two blocks to have one image. -/
def Clash [Add X] (L : List ((X × X) × X)) : Prop := ∃ u w, u ≠ w ∧ ∀ f, Solves L f → f u = f w
end Vrf.Symmetric.AesSum
