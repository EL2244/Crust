import Mathlib

/-! # Diophantine sets of numbers -/

namespace Complexity

/-- Mathlib's `Dioph` with one parameter: `A` consists of the values of the parameter for which a polynomial with integer
coefficients has a zero in natural numbers. The theorem `isDiophantine_iff` says this with an `MvPolynomial`. -/
abbrev IsDiophantine (A : Set ℕ) : Prop := Dioph {v : Unit → ℕ | v () ∈ A}

end Complexity
