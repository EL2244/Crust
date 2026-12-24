import NodeHiding.ViewDefinitions
/-! Toy circuits for the instance and the emptiness tests of the view. Definitions. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- the row that reads one word -/
def unit (u j u' j' : ℕ) : F := if u' = u ∧ j' = j then 1 else 0
/-- a b = d in lanes 1 and 2, d = x₀ in the linear lane, bit · bit = bit in lane 0 -/
def toy : Circ F where
  M s _ := if s = 0 ∨ s = 16 then unit 65 0 else if s = 1 ∨ s = 24 then unit 65 1
    else if s = 2 ∨ s = 8 then unit 65 2 else if s = 3 then unit 65 2 - unit 64 168 else 0
  A := unit
  B := unit
  C := unit
def tb (x : Fin 8 → K) (a b : K) (u j : ℕ) : K :=
  if u = 64 then (if 168 ≤ j then nat x (j - 168) else 0)
  else if u = 65 then (if j = 0 then a else if j = 1 then b else if j = 2 then a * b else 0) else 0
/-- a circuit whose linear lane reads the zone word W[0, 0] -/
def toyZ : Circ F := ⟨fun s _ => if s = 3 then unit 0 0 else 0, 0, 0, 0⟩
end NodeHiding
