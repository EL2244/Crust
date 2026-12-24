import DecodingToLWE.Preliminaries.Reductions.Hardness

/-! # The assumptions on few errors, against programs

What the proof uses of All-Weights and of Polylog-Decoding. The code has length `2 n`. Neither statement fixes the number of
errors: it is enough that some number below the stated bound is hard. -/

namespace DecodingToLWE
open Filter
variable [Subroutines]

/-- Decoding is hard with fewer errors than any given power of the length. -/
def FewErrorsForPrograms : Prop :=
  ∀ e a : ℕ, ∀ᶠ n in atTop, ∃ t, 1 < t ∧ t ^ e ≤ n ∧ ProgramHard (decoding n t).adv (n ^ a)

/-- With ℓ = ⌊log n⌋, decoding at most ℓ ^ (κ / D) errors is 2 ^ (ℓ ^ (μ / D))-hard. -/
def PolylogDecodingForPrograms (κ μ D : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ t, 1 < t ∧ t ^ D ≤ Nat.log 2 n ^ κ ∧ ∀ l, l ^ D ≤ Nat.log 2 n ^ μ → ProgramHard (decoding n t).adv (2 ^ l)

end DecodingToLWE
