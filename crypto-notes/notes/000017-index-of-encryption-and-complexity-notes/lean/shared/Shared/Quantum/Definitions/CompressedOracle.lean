import Shared.Quantum.Definitions.Queries

/-! # Zhandry's compressed oracle

It answers superposition queries to a random function from `X` to `Y`, and its memory holds a superposition of partial
functions, starting with the empty one. -/

noncomputable section
namespace Shared.Quantum
open Matrix
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A database is a partial function; `none` is the symbol ⊥. -/
abbrev Database (X Y : Type) : Type := X → Option Y

def Database.empty : Database X Y := fun _ => none

/-- The number of entries. -/
def Database.size (D : Database X Y) : ℕ := (Finset.univ.filter fun x => (D x).isSome).card

/-- The uniform superposition of all values in one cell of the database. -/
def uniformCell (Y : Type) [Fintype Y] : Ket (Option Y) := fun c => c.elim 0 (uniformKet Y)

/-- The reflection that exchanges |⊥⟩ with the uniform superposition and fixes all that is orthogonal to both. -/
def compression (Y : Type) [Fintype Y] [DecidableEq Y] : Op (Option Y) :=
  1 - ketbra (ket none - uniformCell Y) (ket none - uniformCell Y)

open Classical in
/-- `U` on cell `x` of a table, and the identity on the other cells. -/
def onCell {C : Type} (x : X) (U : Op C) : Op (X → C) :=
  of fun D' D => if ∀ z, z ≠ x → D' z = D z then U (D' x) (D x) else 0

/-- Compresses, or decompresses, the cell that the query register names. -/
def compressQueried (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] : Op ((X × Y) × Database X Y) :=
  controlled fun q => onCell q.1 (compression Y)

/-- |x, y⟩|D⟩ ↦ |x, y + D x⟩|D⟩, where ⊥ is read as 0. -/
def readDatabase (X Y : Type) [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] : Op ((X × Y) × Database X Y) :=
  basisMap fun p => ((p.1.1, p.1.2 + (p.2 p.1.1).getD 0), p.2)

/-- One query to the compressed oracle: decompress the cell, read it, and compress it again. -/
def compressedQuery (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    Op ((X × Y) × Database X Y) :=
  compressQueried X Y * readDatabase X Y * compressQueried X Y

end Shared.Quantum
