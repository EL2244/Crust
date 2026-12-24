import FunctionInversion.Definitions

/-!
# With advice, random functions are harder to invert than permutations

Inverting a random function takes `S T = Ω(N log² N)`, while the cost for permutations is `S T = Θ(N log N)`.

Logarithms are to base 2, and `Nat.clog 2 N` is `⌈log N⌉`. Where the paper fixes `T = N ^ α` with `0 < α < 1`, these
statements allow every `T` between `N ^ δ` and `N ^ (1 - δ)`.
-/

namespace FunctionInversion
open Real

/-! ## Random functions -/

/-- For `M ≤ N ≤ M / ε` and `C ≤ T ≤ M / C`, every `(S, T)`-inverter that succeeds on a random function with probability
at least `ε` has `S T ≥ c M log² min(T, M / T)`. -/
def TradeOff (ε c C : ℝ) : Prop :=
  ∀ (M N S T : ℕ) [NeZero M] [NeZero N], M ≤ N → (N : ℝ) ≤ M / ε → C ≤ T → (T : ℝ) ≤ M / C →
    ∀ 𝒜 : Law (Inverter M N S T), ε ≤ success 𝒜 (randomFunction M N) →
      c * M * logb 2 (min (T : ℝ) ((M : ℝ) / T)) ^ 2 ≤ S * T

/-- **Theorem 1.2.** The trade-off holds for every success probability, with constants that depend only on it. -/
def FunctionLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c > 0, ∃ C > 0, TradeOff ε c C

/-- One can take `c = 10⁻¹¹ ε³` and `C = 2 ^ (10⁶ ε ^ (-3/2))`. -/
def ExplicitConstants : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → TradeOff ε (ε ^ 3 / 10 ^ 11) (2 ^ (10 ^ 6 / √(ε ^ 3)))

/-- **Inverting a random function with constant probability requires `S T = Ω(N log² N)`.** -/
def RandomFunctionsNeedLogSquared : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ c > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ (N S T : ℕ) [NeZero N], N₀ ≤ N → (N : ℝ) ^ δ ≤ T → T ≤ (N : ℝ) ^ (1 - δ) →
      ∀ 𝒜 : Law (Inverter N N S T), ε ≤ success 𝒜 (randomFunction N N) → c * N * logb 2 N ^ 2 ≤ S * T

/-- **Section 3.** Once `log min(T, N / T)` exceeds a suitable multiple of `√(log N)`, the product `S T` exceeds any given
multiple of `N log N`. -/
def BeyondOneLogarithm : Prop :=
  ∀ ε a : ℝ, 0 < ε → ∃ b : ℝ,
    ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T → b * √(logb 2 N) ≤ logb 2 (min (T : ℝ) ((N : ℝ) / T)) →
      ∀ 𝒜 : Law (Inverter N N S T), ε ≤ success 𝒜 (randomFunction N N) → a * N * logb 2 N ≤ S * T

/-! ## Permutations

Both bounds were known. They are proved here so that the comparison rests on nothing else. -/

/-- **Every permutation can be inverted with `S T ≤ 4 N ⌈log N⌉`** (Hellman, Yao). -/
def PermutationUpperBound : Prop :=
  ∀ (N T : ℕ) [NeZero N], 1 ≤ T →
    ∃ (S : ℕ) (A : Inverter N N S T), A.InvertsEveryPermutation ∧ S * T ≤ 4 * N * Nat.clog 2 N

/-- **Inverting a random permutation with constant probability requires `S T = Ω(N log N)`.** -/
def PermutationLowerBound : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ c > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ (N S T : ℕ) [NeZero N], N₀ ≤ N → 1 ≤ T → T ≤ (N : ℝ) ^ (1 - δ) →
      ∀ 𝒜 : Law (Inverter N N S T), ε ≤ success 𝒜 (randomPermutation N) → c * N * logb 2 N ≤ S * T

/-! ## The separation -/

/-- **With the same number of queries, a random function needs more advice than any permutation, by a factor of
`Ω(log N)`.** Some `S₀` bits suffice to invert every permutation everywhere, but `c S₀ log N` bits are needed to invert
a random function even with probability `ε`. -/
def Separation : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ c > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ (N T : ℕ) [NeZero N], N₀ ≤ N → (N : ℝ) ^ δ ≤ T → T ≤ (N : ℝ) ^ (1 - δ) →
      ∃ S₀ > 0, (∃ B : Inverter N N S₀ T, B.InvertsEveryPermutation) ∧
        ∀ (S : ℕ) (𝒜 : Law (Inverter N N S T)), ε ≤ success 𝒜 (randomFunction N N) → c * S₀ * logb 2 N ≤ S

/-- **The separation at a given size.** For `T = √N` and `log N ≥ 2 · 10¹²`, an inverter that always succeeds on a random
function needs more advice than one that inverts every permutation. -/
def SeparationAtSquareRoot : Prop :=
  ∀ (N T : ℕ) [NeZero N], T ^ 2 = N → 2 * 10 ^ 12 ≤ logb 2 N →
    ∃ S₀, (∃ B : Inverter N N S₀ T, B.InvertsEveryPermutation) ∧
      ∀ (S : ℕ) (𝒜 : Law (Inverter N N S T)), success 𝒜 (randomFunction N N) = 1 → S₀ < S

end FunctionInversion
