import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.Definitions.NoisyEquations

/-!
# Asymptotic security

The library defines LPN (`lpn`, `DecisionLPN`), weak and full pseudorandom functions at one length (`WeakPRF`, `PRF`),
and the levels `Polynomially` and `Subexponentially`. Attackers are circuits. Here is what Section 3.1 adds to that.
-/

namespace WeightedVote
open Complexity Cryptography Filter

/-- For every `c`, attackers of size `s = 2 ^ (lg N) ^ c` have advantage at most `1 / s` for all large `N`. -/
def QuasiPolynomially : Level := fun P => ∀ c : ℕ, AtSize (fun N => 2 ^ N.log2 ^ c) P

/-- The noise rate `η N` is at most `1/2 - N ^ (-d)` for all large `N`. -/
def BelowHalf (d : ℕ) (η : ℕ → ℝ) : Prop := ∀ᶠ N : ℕ in atTop, 0 ≤ η N ∧ η N ≤ 1 / 2 - 1 / (N : ℝ) ^ d

variable {K : ℕ → Type} [∀ N, Finite (K N)] [∀ N, Nonempty (K N)]

/-- `F` is a weak pseudorandom function at the level `L`. An attacker may see as many random examples as it has gates. -/
def IsWeakPRF (L : Level) (F : ∀ N, K N → Str N → F2) : Prop := L fun N S ε => ∀ q ≤ S, WeakPRF (F N) q S ε

/-- `F` is a pseudorandom function at the level `L`. An attacker chooses its inputs adaptively. -/
def IsPRF (L : Level) (F : ∀ N, K N → Str N → F2) : Prop := L fun N => PRF (F N)

end WeightedVote
