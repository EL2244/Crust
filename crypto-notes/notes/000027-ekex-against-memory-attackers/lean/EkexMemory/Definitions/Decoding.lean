import EKEX.Definitions.Codes

/-! # The field, and Alice's decoding -/

noncomputable section
namespace EkexMemory
open EKEX

/-- The field has 53 elements, and ι = 23. -/
instance : Modulus 53 := ⟨23, by decide, by decide, by decide, by decide, by decide⟩

variable {p : ℕ} [Modulus p] {ν d : ℕ}

/-- How badly the vector `y` fits the noisy equations ⟨μ, y⟩ = r, given as pairs (μ, r). The noise is even, so we halve it. -/
def leeDistance (equations : Fin ν → (Fin d → ZMod p) × ZMod p) (y : Fin d → ZMod p) : ℕ :=
  ∑ i, lee (((equations i).2 - (equations i).1 ⬝ᵥ y) / 2)

/-- All vectors, in lexicographic order. -/
def vectors (p d : ℕ) : List (Fin d → ZMod p) := (FinEnum.toList (Fin d → Fin p)).map fun y i => (y i).val

/-- Minimum-distance decoding: the first of the vectors that fit best. -/
@[irreducible] def decode (equations : Fin ν → (Fin d → ZMod p) × ZMod p) : Fin d → ZMod p :=
  ((vectors p d).argmin (leeDistance equations)).getD 0

end EkexMemory
