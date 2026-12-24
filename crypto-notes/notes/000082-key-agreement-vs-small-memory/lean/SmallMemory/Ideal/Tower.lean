import SmallMemory.Ideal.Protocol

/-!
# The levels of the tree

This is all that the induction uses about the protocol. Each value of the fixed data of Section 6.2 gives a tower.
-/

noncomputable section
namespace SmallMemory

/-- The rows of level `t`. -/
abbrev Rows (n h t : ℕ) := Fin (width n h t) × ZMod (size n h t)

/-- A way to hang the rows `Row`, with `k` tokens each, on the tables of level `t`. -/
abbrev WiringAt (n h t : ℕ) (Row : Type) (k : ℕ) :=
  Wiring (Input n) (Output n) (Fin (width n h t)) (ZMod (size n h t)) (ZMod (size n h (t + 1))) (Word n) Row k

/-- The levels `0, …, h`, in which a row needs four tokens of the level below, and one row on top of them that needs `n`. -/
structure Tower (n h : ℕ) where
  level : ∀ t, Law (Layout (Input n) (Output n) (Rows n h t))
  level_succ : ∀ t < h, ∃ W : WiringAt n h t (Rows n h (t + 1)) 4, level (t + 1) = W.next (level t)
  top : WiringAt n h h Unit n

/-- Level `h + 1`, whose only row holds the key. -/
def Tower.root {n h : ℕ} (tower : Tower n h) : Law (Layout (Input n) (Output n) Unit) := tower.top.next (tower.level h)

end SmallMemory
