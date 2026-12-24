import LovaszSchrijver.Cells.System

/-!
# Frames and cells (Definition 4.1)

A block consists of `L` arrays of `L` entries. A frame marks one entry in each array and gives it a mask. A block encodes
the bit `b` if each marked entry is its mask plus `b`; the other entries are decoys. A pointer encodes `b` if it addresses
a marked entry and carries its mask plus `b`. The selector, which the paper includes in the frame, is kept separate here.

We take `[L]` to be a plane `Z × Z` over a finite abelian group, because `Cells/ThreeLines` uses lines in it.
-/

noncomputable section

namespace LSLowerBound

/-- The set `[L]`. -/
abbrev Plane (Z : Type) := Z × Z

/-- An entry for each array and each position in it. -/
abbrev Block (Z : Type) := Plane Z × Plane Z → Bool

/-- An array, a position in it, and a bit. -/
abbrev Pointer (Z : Type) := (Plane Z × Plane Z) × Bool

/-- The frame of one block: for each array, the marked position and its mask. -/
abbrev Marks (Z : Type) := Plane Z → Plane Z × Bool

variable {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- A uniform block that encodes `b`. -/
def blockCell (marks : Marks Z) (b : Bool) : Law (Block Z) :=
  law fun (decoys : Block Z) a => if a.2 = (marks a.1).1 then (marks a.1).2 ^^ b else decoys a

/-- A uniform pointer that encodes `b`. -/
def pointerCell (marks : Marks Z) (b : Bool) : Law (Pointer Z) :=
  law fun array : Plane Z => ((array, (marks array).1), (marks array).2 ^^ b)

/-- The cell `Col(σ)`, with one block for each coordinate of `σ`. -/
def columnCell (frame : ι → Marks Z) (σ : ι → Bool) : Law (ι → Block Z) := Law.pi fun i => blockCell (frame i) (σ i)

/-- The cell `Row(s)`, given the frames of the selected blocks. -/
def rowCell (frame : ι → Marks Z) (s : ι → Bool) : Law (ι → Pointer Z) := Law.pi fun i => pointerCell (frame i) (s i)

end LSLowerBound
