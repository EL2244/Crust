import Mathlib

/-! # Sums of products of lookups

Of the statements, only Proposition 10.1 uses this definition. -/

namespace CircuitMinimization

/-- A sum of ν products of K lookups, as a function of a description d of v bits and a point x of n bits. The point determines
the tables, and the description points into them. -/
structure LookupFormula (n v ν K g : ℕ) : Type where
  /-- Each of the g bits of a pointer is copied from a fixed position of the description, or is 0. -/
  position : Fin ν → Fin K → Fin g → Option (Fin v)
  /-- The entry of a table at a pointer, as a function of the point. -/
  entry : Fin ν → Fin K → (Fin g → ZMod 2) → (Fin n → ZMod 2) → ZMod 2

variable {n v ν K g : ℕ} (F : LookupFormula n v ν K g)

/-- The pointer of lookup k in product i. -/
def LookupFormula.pointer (i : Fin ν) (k : Fin K) (d : Fin v → ZMod 2) : Fin g → ZMod 2 :=
  fun j => (F.position i k j).elim 0 d

/-- The function that the description d stands for. -/
def LookupFormula.value (d : Fin v → ZMod 2) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, ∏ k, F.entry i k (F.pointer i k d) x

end CircuitMinimization
