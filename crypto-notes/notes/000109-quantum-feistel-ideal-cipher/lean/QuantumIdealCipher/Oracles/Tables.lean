import QuantumIdealCipher.Oracles.Entries

/-! # Tables

A database is a set, and its place in memory must not reveal the order in which its entries arrived. So a table keeps
them in its first cells in a uniformly random order, as in the Fisher–Yates shuffle. Cell `i` comes with a die that has
`i + 1` faces. When that cell is first needed, the die says where the new entry goes, and the entry that was there moves
to cell `i`. The die can then be erased, because the position of the new entry shows what it was.

The paper numbers the empty cells instead (Definitions 9.7 and 9.8). With dice, the first state of a table is a product
over its cells, and a cell can be added at any time. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {s : ℕ} {V : Type} [Zero V]

/-- The control data of a table with `s` cells: the tag of each occupied cell, and the dice. -/
abbrev Labels (σ : Shape) (s : ℕ) : Type := (Fin s → Option σ.Tag) × ((i : Fin s) → Fin (i + 1))

/-- The word registers of a table. -/
abbrev Cells (σ : Shape) (s : ℕ) : Type := Fin s × σ.Part

/-- A table with `s` cells. -/
abbrev Table (σ : Shape) (s : ℕ) (V : Type) : Type := Labels σ s × (Cells σ s → V)

/-- The entry in a cell. -/
def Table.cell (T : Table σ s V) (i : Fin s) : Option (Entry σ V) := (T.1.1 i).map fun tag => ⟨tag, fun p => T.2 (i, p)⟩

/-- The first cells hold the entries of `l` and their dice are erased. The words of the other cells are zero. -/
structure Table.Lists (T : Table σ s V) (l : List (Entry σ V)) : Prop where
  fits : l.length ≤ s
  tag : ∀ i : Fin s, T.1.1 i = l[i.val]?.map Entry.tag
  word : ∀ (i : Fin s) p, T.2 (i, p) = l[i.val]?.elim 0 (·.word p)
  die : ∀ i : Fin s, i.val < l.length → T.1.2 i = 0

/-- The table holds each entry of `A` once, in some order. -/
def Table.Holds (T : Table σ s V) (A : Set (Entry σ V)) : Prop := ∃ l, T.Lists l ∧ l.Nodup ∧ {e | e ∈ l} = A

end QuantumIdealCipher
