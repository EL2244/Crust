import CellSpec.CellRelation
/-! The predicate X (Absent, in A.11 of the cell design) and the cleared leaf. -/
namespace ClearedLeafRows
open TowerField Leaf
variable (P : Cell.Par)
/-- octal digits from the top; digit 85 is the last bit -/
def digit (k : Dg) (i : Nat) : Nat := if i < 85 then k.nat >>> (253 - 3 * i) % 8 else k.nat % 2
abbrev Lf := Dg × Dg × Dg
/-- leaf: H_qt on 96 B; node: H_qt on 64 B -/
def hL (c : Lf) : Dg := Cell.H P "qt" (c.1.l ++ c.2.1.l ++ c.2.2.l)
def hN (a b : Dg) : Dg := Cell.H P "qt" (a.l ++ b.l)
def step (b : Bool) (x s : Dg) : Dg := if b then hN P s x else hN P x s
/-- one octal level: the three siblings, bottom first -/
abbrev Lvl := Dg × Dg × Dg
def up (d : Nat) (l : Lvl) (x : Dg) : Dg := step P (d.testBit 2) (step P (d.testBit 1) (step P (d.testBit 0) x l.1) l.2.1) l.2.2
/-- the value j levels above a subtree s that sits at level c + n on k's path -/
def reroot (c n : Nat) (k : Dg) (p : Nat → Lvl) (s : Dg) : Nat → Dg
  | 0 => s
  | j+1 => up P (digit k (c + n - 1 - j)) (p (c + n - 1 - j)) (reroot c n k p s j)
def PathOk (c n : Nat) (k : Dg) (leaf : Lf) (p : Nat → Lvl) (rt : Dg) : Prop := reroot P c n k p (hL P leaf) n = rt
/-- the witness of X: depth, leaf, levels -/
structure XW where
  n : Nat
  leaf : Lf
  p : Nat → Lvl
def X (c dmax : Nat) (rt nf : Dg) (u : XW) : Prop := u.n ≤ dmax ∧ PathOk P c u.n nf u.leaf u.p rt ∧ u.leaf.1 ≠ nf ∧ u.leaf.2.1 ≠ nf ∧ u.leaf.2.2 ≠ nf
/-- keyed BLAKE3 under K_st on 168 bytes: [c] first -/
def Hcl (m : List K) : Dg := Cell.H P "st" m
/-- the leaf a level-1 node puts in its map for a cell with digest d -/
def ClearingLeaf (c : Nat) (d out nf0 rt0 nf1 rt1 : Dg) (u0 u1 : XW) : Prop :=
  out = d ∨ out = Hcl P ([n64 c] ++ d.l ++ nf0.l ++ rt0.l ++ nf1.l ++ rt1.l) ∧ (rt0 ≠ Z → X P c 17 rt0 nf0 u0) ∧ (rt1 ≠ Z → X P c 17 rt1 nf1 u1)
def oct (c : Nat → Dg) : Dg := hN P (hN P (hN P (c 0) (c 1)) (hN P (c 2) (c 3))) (hN P (hN P (c 4) (c 5)) (hN P (c 6) (c 7)))
/-- The trie root R_i. The first argument is the number of digits left, 86 - i, which bounds the recursion. -/
def R : Nat → Nat → List Dg → Dg
  | 0, _, L => hL P (L.getD 0 Z, L.getD 1 Z, L.getD 2 Z)
  | f+1, i, L => if L.length ≤ 3 then R 0 i L else oct P fun j => R f (i + 1) (L.filter (digit · i = j))
def put (c : Lf) (j : Nat) (x : Dg) : Lf := if j = 0 then (x, c.2) else if j = 1 then (c.1, x, c.2.2) else (c.1, c.2.1, x)
end ClearedLeafRows
