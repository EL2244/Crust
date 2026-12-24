import CircuitBounds.Basics.Trees
import Shared.Complexity.Definitions.DecisionTree
import Shared.Probability.Basic
/-!
# Blocks, cells and records

This is all that Section 12 has to know about the masked circuit. A block stands for one node on one input, and its cells
for the copies of that node (Definition 11.3). In each block the cell at the pointer is free: it holds true values. The
other cells are fixed, and hold decoys. A variable reads one cell, and may also read a tag that comes with it.
-/
noncomputable section
namespace CircuitBounds.Switching
variable {A G B Bit Pos Tag V : Type}

/-- A cell holds two bits, one for each argument of a gate. -/
abbrev Content := Fin 2 → Bool

/-- The record of a block: its pointer, and a tag and a content for each cell. The content that is listed for the free cell
is a dummy, which no variable reads. -/
abbrev Block (Pos Tag : Type) := Pos × (Pos → Tag × Content)

/-- The record of one cell, with the pointer of its block. -/
def Block.cell (b : Block Pos Tag) (σ : Pos) : Pos × Tag × Content := (b.1, b.2 σ)

/-- The records of all blocks. A cell is an element of `B × Pos`. -/
abbrev Table (B Pos Tag : Type) := B → Block Pos Tag

namespace Table
variable (z : Table B Pos Tag) (v : B × Pos)

def IsFree : Prop := (z v.1).1 = v.2
def tag : Tag := ((z v.1).2 v.2).1
def content : Content := ((z v.1).2 v.2).2

end Table

/-! ## Each variable reads one cell -/

/-- What the free cell of a block holds, in terms of the variables of `Ψ`, and the constraint that goes with it. Three
questions determine both. -/
structure FreeCell (Ψ : Constraints V) where
  content : (V → Bool) → Content
  constraint : (V → Bool) → Prop
  implied : Ψ.OneImplies constraint
  questions : List (Atom V)
  few : questions.length ≤ 3
  determined : ∀ y y', (∀ a ∈ questions, a.eval y = a.eval y') → content y = content y' ∧ (constraint y ↔ constraint y')

/-- A fixed cell needs no questions. -/
def FreeCell.fixed {Ψ : Constraints V} (a : Content) : FreeCell Ψ :=
  ⟨fun _ => a, fun _ => True, .inl fun _ => trivial, [], by simp, by simp⟩

/-- A cell, and a function of its tag and content. -/
structure Reading (B Pos Tag : Type) where
  cell : B × Pos
  fn : Tag → Content → Bool

/-- The conclusion of **Lemma 11.4**, for one table of records: `value` is what the reading gives, under every assignment
that satisfies the constraint of the cell. -/
structure Reading.Gives {Ψ : Constraints V} (R : Reading B Pos Tag) (z : Table B Pos Tag) (free : B → FreeCell Ψ)
    (value : (V → Bool) → Bool) : Prop where
  ifFixed : ¬z.IsFree R.cell → ∀ y, value y = R.fn (z.tag R.cell) (z.content R.cell)
  ifFree : z.IsFree R.cell → ∀ y, (free R.cell.1).constraint y → value y = R.fn (z.tag R.cell) ((free R.cell.1).content y)

/-! ## Where the records come from -/

/-- The conclusion of **Lemma 11.5**. Each gate `g` has a string of bits `r g (α, ·)` for each input `α`. Once the strings
of the earlier gates are fixed, the record of the block `(α, g)` is a function of its own string. It is uniform if that
string is, and the record of any one cell can be found with `q` adaptive queries. -/
def FreshRecords [LT G] (records : (G → A × Bit → Bool) → Table (A × G) Pos Tag) (q : ℕ) [Finite Bit] [Finite Pos]
    [Nonempty Pos] [Finite Tag] [Nonempty Tag] : Prop :=
  ∀ (r : G → A × Bit → Bool) α g, ∃ φ : (Bit → Bool) → Block Pos Tag,
    (∀ r', (∀ g' < g, r' g' = r g') → records r' (α, g) = φ fun j => r' g (α, j)) ∧
    law φ = unif (Block Pos Tag) ∧ ∀ σ, Complexity.HasDecisionTree (fun s => (φ s).cell σ) q

end CircuitBounds.Switching
