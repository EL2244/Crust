import Standards.Fips202.Lemmas
import Mathlib.Data.ZMod.Basic

/-! The step χ of FIPS 202 on one row, over the field of two elements. -/
namespace Words
open Standards Standards.Fips202
variable {b : Nat} [Width b]

/-- Row `(y, z)` of a state. -/
def row (A : StateArray b) (y : Fin 5) (z : Fin (w b)) (x : Fin 5) : ZMod 2 := if A[x, y, z] then 1 else 0

theorem row_chi (A : StateArray b) (y z x) :
    row (χ A) y z x = row A y z x + (row A y z (x + 1) + 1) * row A y z (x + 2) := by
  have e : ∀ x : Fin 5, ((x : Int) + 1) mod 5 = x + 1 ∧ ((x : Int) + 2) mod 5 = x + 2 := by decide
  simp only [row, χ, get_array, e]
  generalize A[x, y, z] = p, A[x + 1, y, z] = q, A[x + 2, y, z] = r
  revert p q r; decide

end Words
