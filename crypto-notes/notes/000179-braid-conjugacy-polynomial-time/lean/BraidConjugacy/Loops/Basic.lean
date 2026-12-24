import BraidConjugacy.Loops.Order

/-!
# Simple loops, their codes and their sizes

Where the paper stirs closed curves and arcs, we stir simple loops at a base point on the boundary. The size of a loop
plays the part of the number of bits of its normal coordinates.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

/-- `x` is a non-trivial simple loop among the first `n` pegs. -/
structure IsLoop (n : ℕ) (x : F) : Prop where
  mem : x ∈ Fr 0 n
  ne_one : x ≠ 1
  simple : Simple x

/-- `x` is a simple loop around some of the first `n` pegs, but not all of them. -/
structure Essential (n : ℕ) (x : F) : Prop extends IsLoop n x where
  ne_boundary : x ≠ around 0 n
  ne_boundary_inv : x ≠ (around 0 n)⁻¹

/-- Loops are too long to write out. The algorithms write a loop as a braid word applied to a short loop. -/
abbrev LoopCode : Type := Word × Word

/-- The loop that a code stands for. -/
def loop (c : LoopCode) : F := braid c.1 • mk c.2

/-- The total winding number around the pegs, which is the sum of the exponents. -/
def winding (w : Word) : ℤ := (w.map fun l => cond l.2 1 (-1)).sum

/-- The loop has length at most `2 ^ H`, and none of its initial parts winds more than `H` times. For a simple loop, the
least such `H` is polynomially related to the length of its shortest code. Unlike that length, it grows only by a small
summand when loops are cut and pasted, and this keeps repeated operations polynomial. -/
structure Small (H : ℕ) (x : F) : Prop where
  norm_le : x.norm ≤ 2 ^ H
  winding_le : ∀ p, p <+: x.toWord → |winding p| ≤ H

end BraidConjugacy
