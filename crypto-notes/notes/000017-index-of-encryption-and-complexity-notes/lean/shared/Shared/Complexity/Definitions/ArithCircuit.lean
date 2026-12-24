import Mathlib

/-!
# Arithmetic circuits

The size of a circuit is its number of additions, subtractions and multiplications. The inputs and the constants are free.
The constants are arbitrary elements of the ground ring `R`. There is no division, no branching and no bound on the degree.

A circuit can be evaluated in any algebra over its ring of constants. Its values in that ring are the function that it
computes. Its values at the variables of a polynomial ring are the polynomials that it computes, which over a finite
field is the stronger notion.
-/

namespace Complexity

/-- The arithmetic operations. -/
inductive ArithOp
  | add | sub | mul
deriving DecidableEq

def ArithOp.eval {A : Type} [Ring A] : ArithOp → A → A → A
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- A circuit with constants in `R`, inputs indexed by `ι` and outputs indexed by `κ`. Each operand of the gate `j` is an
input, a constant or one of the `j` earlier gates. -/
structure ArithCircuit (R ι κ : Type) where
  size : ℕ
  op : Fin size → ArithOp
  (left right : (j : Fin size) → ι ⊕ R ⊕ Fin j)
  out : κ → ι ⊕ R ⊕ Fin size

namespace ArithCircuit

variable {R ι κ A : Type} [CommRing R] [Ring A] [Algebra R A] (C : ArithCircuit R ι κ) (x : ι → A)

/-- The value of the gate `j` on the input `x`. -/
def value (j : Fin C.size) : A :=
  let read : ι ⊕ R ⊕ Fin j → A := Sum.elim x (Sum.elim (algebraMap R A) fun i => value ⟨i, i.2.trans j.2⟩)
  (C.op j).eval (read (C.left j)) (read (C.right j))
termination_by j.val

/-- The outputs on the input `x`. -/
def eval (k : κ) : A := Sum.elim x (Sum.elim (algebraMap R A) (C.value x)) (C.out k)

end ArithCircuit

end Complexity
