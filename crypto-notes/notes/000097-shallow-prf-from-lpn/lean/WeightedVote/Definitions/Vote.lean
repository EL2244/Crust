import Shared.Cryptography.Definitions.Attackers

/-!
# The weighted vote

This is equation (1.1). There are `R` levels of `T` voters, and a voter is a secret string of `N` bits. Levels are
numbered from 0 here and from 1 in the paper, so level `r` has the weight `2 ^ (r + 1)`.
-/

namespace WeightedVote
open Complexity Cryptography

/-- The vote that a bit stands for: `+1` for 0, and `-1` for 1. -/
def sign (b : F2) : ℤ := (-1) ^ b.val

/-- The sum of the votes of one level. -/
def tally {T : ℕ} (v : Str T) : ℤ := ∑ t, sign (v t)

/-- The total of all votes. Each level has twice the weight of the one below. -/
def total {R T : ℕ} (v : Fin R → Str T) : ℤ := ∑ r : Fin R, 2 ^ (r.val + 1) * tally (v r)

/-- The bit that says which side has won. -/
def winner {R T : ℕ} (v : Fin R → Str T) : F2 := if 0 < total v then 1 else 0

/-- **The weighted vote** with the key `σ` on the input `x`. Every voter votes according to its parity of `x`. -/
def vote (N R T : ℕ) (σ : Fin R → Fin T → Str N) (x : Str N) : F2 := winner fun r t => x ⬝ᵥ σ r t

end WeightedVote
