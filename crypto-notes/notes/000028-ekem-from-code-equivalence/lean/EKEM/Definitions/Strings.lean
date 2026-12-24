import Shared.Probability.Definitions

/-! # Bit strings and the random oracle -/

noncomputable section
namespace EKEM

/-- The first `length` bits of an infinite string. -/
def first (length : ℕ) (s : ℕ → Bool) : List Bool := (List.range length).map s

/-- A finite string, continued with zeros. -/
def padded (x : List Bool) (i : ℕ) : Bool := x.getD i false

/-- The number `x` in `width` bits, the least significant first. -/
def binary (width x : ℕ) : List Bool := first width x.testBit

/-- The number with the given bits, the least significant first. -/
def number (x : List Bool) : ℕ := Nat.ofDigits 2 (x.map Bool.toNat)

/-- A result that may be ⊥, as a string: its first bit says whether there is a result. -/
def flagged : Option (List Bool) → List Bool
  | none => [false]
  | some x => true :: x

/-- A uniform string of `length` bits. -/
def randomString (length : ℕ) : Law (List Bool) := law fun x : Fin length → Bool => List.ofFn x

/-- A hash function gives an infinite string, of which the caller reads as much as it needs. -/
abbrev Hash : Type := List Bool → ℕ → Bool

/-- The random oracle, as seen by those whose queries have at most `L` bits of input and `L` bits of output. The bits
that they can read are uniform and independent. -/
def randomOracle (L : ℕ) : Law Hash :=
  law fun (table : (Σ a : Fin (L + 1), Fin a → Bool) × Fin L → Bool) x i =>
    if h : x.length < L + 1 ∧ i < L then table (⟨⟨x.length, h.1⟩, x.get⟩, ⟨i, h.2⟩) else false

end EKEM
