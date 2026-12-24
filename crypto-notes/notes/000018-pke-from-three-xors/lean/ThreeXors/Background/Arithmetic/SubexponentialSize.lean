import Mathlib
import Foundations.Notions.EveryLength
import Foundations.Extra

/-! The subexponential size 2^(n^β). This file serves other papers, and the main theorem does not need it. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Filter Notions

/-- The size `2 ^ n ^ β`, with the exponent rounded down. -/
noncomputable def level (β : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊(n : ℝ) ^ β⌋₊

end Pke.IndependentFactors
