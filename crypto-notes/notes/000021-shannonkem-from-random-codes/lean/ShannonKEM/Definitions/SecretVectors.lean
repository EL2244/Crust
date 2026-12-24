import ShannonKEM.Definitions.Bits
/-!
# The secret vectors and the overlap test
-/
namespace ShannonKEM.Scheme
open Finset Sum
variable {a b l : ℕ} {X : Type}

/-- A vector of length `a + b` after `j` steps. Step `j` sets the position with the rank `d j` among
the positions that are still zero. -/
def vectorOfRanks (d : ℕ → ℕ) : ℕ → Fin a ⊕ Fin b → Bit
  | 0 => fun _ => 0
  | j + 1 => fun x =>
    if (((List.finRange a).map inl ++ (List.finRange b).map inr).filter
      (vectorOfRanks d j · = 0))[d j % (a + b - j)]? = some x then 1 else vectorOfRanks d j x

/-- The number of hash blocks that hold 64 bits for each of the `t` ones of `l` vectors. -/
def blocksFor (l t : ℕ) : ℕ := (l * t + 16) / 17

/-- The multiplicity ν(x): the number of the vectors `e` that have a one in position `x`. -/
def onesAt (e : Table (Fin l) X) (x : X) : ℕ := #{i | e i x = 1}

/-- The bounds B₁, B₂ and B₃ of the overlap test. -/
structure OverlapBounds where (B1 B2 B3 : ℕ)

end ShannonKEM.Scheme

namespace ShannonKEM.Slots
open Finset Scheme

/-- The overlap test: the paper's conditions (iv), (i), (ii) and (iii), in this order. -/
def PassesOverlapTest {l : ℕ} {κ : Type} [Fintype κ] (K : OverlapBounds) (e : Table (Fin l) κ) :
    Prop :=
  (∀ x, onesAt e x ≤ 5) ∧
  ∑ x, 2 ^ onesAt e x ≤ K.B1 ∧
  (∀ i, #{x | e i x = 1 ∧ 2 ≤ onesAt e x} ≤ K.B2) ∧
  ∀ i j, i ≠ j → #{x | e i x = 1 ∧ e j x = 1} ≤ K.B3

end ShannonKEM.Slots
