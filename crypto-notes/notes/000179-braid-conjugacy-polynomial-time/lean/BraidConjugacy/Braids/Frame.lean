import BraidConjugacy.Braids.Action

/-!
# Frames

Cutting the row of pegs into blocks gives a round disc around each block. A frame consists of such cuts and a braid that
carries the round discs to the cross-sections of the tubes.
-/

noncomputable section

namespace BraidConjugacy

/-- A braid word and a set of cuts. The cut `c` lies between the pegs `c - 1` and `c`. -/
abbrev Frame : Type := Word × Finset ℕ

/-- The pegs `lo, …, hi - 1` lie between two consecutive cuts. -/
structure IsBlock (cuts : Finset ℕ) (lo hi : ℕ) : Prop where
  lt : lo < hi
  lo_mem : lo ∈ cuts
  hi_mem : hi ∈ cuts
  no_cut : ∀ c ∈ cuts, c ≤ lo ∨ hi ≤ c

/-- `T` is a frame on `n` strands. The two ends of the row count as cuts. -/
structure Frame.Valid (n : ℕ) (T : Frame) : Prop where
  onStrands : OnStrands 0 n T.1
  zero_mem : 0 ∈ T.2
  last_mem : n ∈ T.2
  le_last : ∀ c ∈ T.2, c ≤ n

/-- The loops of a frame: for each cut, the loop around all the tubes to the left of it. -/
def Frame.loops (T : Frame) : Set F := {x | ∃ c ∈ T.2, braid T.1 • around 0 c = x}

/-- The braids that act only inside the tubes of the frame. -/
def Frame.inside (n : ℕ) (T : Frame) : Subgroup Braid := fixing n T.loops

end BraidConjugacy
