import Shared.Cryptography.Definitions.NoisyEquations

/-!
# The decoding problem SD(n, r, t)

There are `n` positions, `r` checks and `t ≤ n` errors. `Str n` is the space of vectors of length `n` over the field `F2`. A
`Law` is a probability distribution with finite support, and `μ.ex φ` is the mean of `φ`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography

/-- An input `(A | s)`: a matrix of `r` checks on `n` positions, and a bit for each check. -/
abbrev Instance (n r : ℕ) : Type := Matrix (Fin r) (Fin n) F2 × Str r

variable {n r : ℕ}

/-- The advantage of a distinguisher that accepts `I` with probability `accepts I`. It is shown a uniform matrix, and either
the syndrome of a uniform vector with `t` ones or a uniform vector. -/
def advantage (t : ℕ) (accepts : Instance n r → ℝ) : ℝ :=
  |(syndromeDecoding r (fixedWeight n t)).ex (fun (I, _) => accepts I) - (unif (Instance n r)).ex accepts|

/-- The probability of finding the error vector, for a decoder that returns `y` on the input `I` with probability
`returns I y`. -/
def success (t : ℕ) (returns : Instance n r → Str n → ℝ) : ℝ :=
  (syndromeDecoding r (fixedWeight n t)).ex fun (I, e) => returns I e

end AddingPhases
