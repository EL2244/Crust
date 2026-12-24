import Mathlib
/-!
# Strings of bits

A string of bits is a function from its positions to `ZMod 2`. The concatenation of `x` and `y` is
`Sum.elim x y`, and the two parts of `z` are `z ∘ inl` and `z ∘ inr`. A *stream* is a function
`ℕ → Bit`.
-/
namespace ShannonKEM
variable {n m : ℕ}

/-- The field with two elements. -/
abbrev Bit : Type := ZMod 2

/-- The strings of bits with the positions `ι`. -/
abbrev Bits (ι : Type) : Type := ι → Bit

/-- A table has one string for each of its rows `ι`. -/
abbrev Table (ι κ : Type) : Type := ι → κ → Bit

/-- Bit `i` of a string, or 0 beyond its end. -/
def bitAt (x : Fin n → Bit) (i : ℕ) : Bit := if h : i < n then x ⟨i, h⟩ else 0

/-- Bit `p` of a table that is read row by row. -/
def flat (y : Table (Fin n) (Fin m)) (p : ℕ) : Bit :=
  if h : p / m < n ∧ p % m < m then y ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

/-- The number written by the first `n` bits of `x`, lowest bit first. -/
def toNumber (x : ℕ → Bit) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (x i).val * 2 ^ i

end ShannonKEM
