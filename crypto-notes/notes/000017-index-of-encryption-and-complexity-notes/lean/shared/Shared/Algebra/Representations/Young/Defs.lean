import Mathlib

/-! # Hook lengths, contents and standard tableaux

A partition of `n` is identified with its Young diagram `μ`, which has `μ.card = n` and the largest part `μ.rowLen 0`.
The cell `(i, j)` lies in row `i` and column `j`. Rows, columns and the entries of a tableau are all counted from zero. -/

open Finset

namespace YoungDiagram

instance : DecidableEq YoungDiagram := fun _ _ => decidable_of_iff _ YoungDiagram.ext_iff.symm

/-- The diagram without its first row. The number `μ.tail.card` is called the level of `μ`. -/
def tail (μ : YoungDiagram) : YoungDiagram where
  cells := {c ∈ μ.cells | (c.1 + 1, c.2) ∈ μ.cells}
  isLowerSet a _ hba ha := mem_filter.2 ⟨μ.isLowerSet hba (mem_filter.1 ha).1,
    μ.isLowerSet (a := (a.1 + 1, a.2)) ⟨Nat.succ_le_succ hba.1, hba.2⟩ (mem_filter.1 ha).2⟩

/-- The content of a cell: its column minus its row. -/
def content (c : ℕ × ℕ) : ℤ := c.2 - c.1

/-- The hook length of a cell: the number of cells to its right or below it, counting the cell itself. -/
def hookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := #{x ∈ μ.cells | c ≤ x ∧ (x.1 = c.1 ∨ x.2 = c.2)}

end YoungDiagram

/-- A standard Young tableau with the entries `0, …, n - 1`: the entries lie in distinct cells, and the cells above and
to the left of an entry are filled with smaller entries. -/
@[ext] structure StandardTableau (n : ℕ) where
  /-- The cell that holds a given entry. -/
  cell : Fin n → ℕ × ℕ
  injective : cell.Injective
  exists_le : ∀ i, ∀ c ≤ cell i, ∃ j ≤ i, cell j = c

namespace StandardTableau

instance {n : ℕ} : DecidableEq (StandardTableau n) := fun _ _ => decidable_of_iff _ StandardTableau.ext_iff.symm

/-- The diagram that a tableau fills. -/
def shape {n : ℕ} (T : StandardTableau n) : YoungDiagram where
  cells := univ.image T.cell
  isLowerSet a b hba ha := by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := T.exists_le i b hba
    exact mem_image_of_mem _ (mem_univ j)

/-- The content of the cell that holds the entry `i`. -/
def content {n : ℕ} (T : StandardTableau n) (i : Fin n) : ℤ := YoungDiagram.content (T.cell i)

/-- The standard tableaux of shape `μ` with `n` entries. There are none unless `μ.card = n`. -/
abbrev OfShape (n : ℕ) (μ : YoungDiagram) : Type := {T : StandardTableau n // T.shape = μ}

end StandardTableau

/-- The number `f^μ` of standard tableaux of shape `μ`. -/
noncomputable def YoungDiagram.numTableaux (μ : YoungDiagram) : ℕ := Nat.card (StandardTableau.OfShape μ.card μ)
