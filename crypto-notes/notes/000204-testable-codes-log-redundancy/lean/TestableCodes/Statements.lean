import Shared.Complexity.Definitions.PolyTime
import TestableCodes.Definitions

/-!
# Statements

The results of the paper, in its order. `Main.lean` proves them. Read `∃ᶠ N in atTop` as "for infinitely
many `N`", and `∀ᶠ K in atTop` as "for every sufficiently large `K`".
-/

noncomputable section

namespace TestableCodes
open Complexity Filter Finset Matrix

/-! ## Introduction -/

/-- For infinitely many `N`, some binary linear code of length `N` has minimum distance greater than `d`, redundancy at
most `C log₂ N` and a local test. -/
def HasTestableCodes (d : ℕ) (C : ℝ) : Prop :=
  ∃ᶠ N : ℕ in atTop, ∃ (𝒞 : LinearCode F₂ (Fin N)) (T : Law (SpotCheck (Fin N))),
    d < 𝒞.minDist ∧ redundancy 𝒞 ≤ C * Real.logb 2 N ∧ IsLocalTest 𝒞 d T

/-- **Theorem 1.1.** For every distance there are locally testable codes with logarithmic redundancy. -/
def LogarithmicRedundancy : Prop := ∀ d ≥ 1, ∃ C, HasTestableCodes d C

/-- **The constant** in Theorem 1.1 is at most triply exponential in a polynomial in `d`. -/
def TriplyExponentialConstant : Prop := ∃ a : ℕ, ∀ d ≥ 1, HasTestableCodes d (2 ^ 2 ^ 2 ^ (a * d ^ 3))

/-- **The construction is explicit.** Fix `d`. Given `n₀` in unary, a Turing machine prints a number `n` between `n₀`
and `C n₀`, and a list of hashes on the `2 ^ n` positions. It takes time polynomial in `n₀`, and hence in the logarithm
of the length. The buckets of these hashes define the code of Theorem 1.1, and the test reads `⌊2 ^ K / d⌋` of them,
chosen uniformly. -/
def ExplicitConstruction : Prop :=
  ∃ a : ℕ, ∀ d ≥ 1, ∃ (K : ℕ) (algorithm : ℕ → HashList K), PolyTime algorithm ∧ ∀ n₀ ≥ 1,
    let C := 2 ^ 2 ^ 2 ^ (a * d ^ 3)
    let ⟨n, _, hashes⟩ := algorithm n₀
    n ∈ Icc n₀ (C * n₀) ∧ (d : ℕ) < (bucketCode hashes).minDist ∧ redundancy (bucketCode hashes) ≤ C * n ∧
      IsLocalTest (bucketCode hashes) d (bucketTest (law hashes) (2 ^ K / d))

/-- **Theorem 1.2.** A small-set expander on `M` vertices can have `M ^ α` eigenvalues close to `1`. The matrix of the
walk is symmetric, since every step is its own inverse, and its eigenvalues are listed with multiplicity. -/
def SmallSetExpanders : Prop :=
  ∀ η > (0 : ℝ), ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ᶠ m : ℕ in atTop,
    ∃ (𝒟 : Law (Fin m → F₂)) (symmetric : (cayleyWalk 𝒟).IsHermitian),
      let M : ℝ := 2 ^ m
      M ^ α ≤ #{i | 1 - η ≤ symmetric.eigenvalues i} ∧
        ∀ S : Finset (Fin m → F₂), S.Nonempty → #S ≤ β * M → 1 - η ≤ expansion (cayleyWalk 𝒟) S

/-! ## The test (Section 7) -/

/-- **Theorem 7.1**, with its running time. A space of `O (n)` parity checks has a random hash that counts
errors. The hash is uniform on a list that is printed in polynomial time. The paper adds a uniform constant term to the
hash, which only renames the buckets. It also asks that `K` be even and `γ ≤ 1 / 2`, which is not needed. -/
def ManyOddBuckets : Prop :=
  ∀ d ≥ 1, ∀ γ > (0 : ℝ), ∀ᶠ K in atTop, ∃ (C : ℕ) (algorithm : ℕ → HashList K), PolyTime algorithm ∧ ∀ n₀ ≥ 1,
    let ⟨n, _, hashes⟩ := algorithm n₀
    n ∈ Icc n₀ (C * n₀) ∧ ∃ V : LinearCode F₂ (Position n), V.dim ≤ C * n ∧ CountsErrors V (law hashes) d γ

/-- The test can consist of one random parity check, which reads every position with probability `2 ^ -κ`. A word within
distance `d` of the code violates it almost as often as that allows, and the bound for distance `d` holds for all words
beyond. -/
def HasSingleCheck (ε : ℝ) (d κ C : ℕ) : Prop :=
  ∀ n₀ ≥ 1, ∃ n ∈ Icc n₀ (C * n₀), ∃ (𝒞 : LinearCode F₂ (Position n)) (check : Law (Word n)),
    -- (a)
    TranslationInvariant 𝒞 ∧ d < 𝒞.minDist ∧ redundancy 𝒞 ≤ C * n ∧
    -- (b)
    (∀ c ∈ check.support, c ∈ 𝒞.dual ∧ (hammingNorm c : ℝ) ≤ 5 / 2 * 2 ^ n / 2 ^ κ) ∧
    (∀ z, (check.pr fun c => c z = 1) = 1 / 2 ^ κ) ∧
    -- (c)
    ∀ x, (1 - ε) * (min (distanceTo 𝒞 x) d : ℕ) / 2 ^ κ ≤ check.pr fun c => c ⬝ᵥ x = 1

/-- **Theorem 7.2.** One random parity check is enough. -/
def SingleParityCheck : Prop :=
  ∀ (ε : ℝ) (d κ : ℕ), 0 < ε → ε < 1 → 1 ≤ d → Real.logb 2 (d / ε) + 3 ≤ κ → ∃ C, HasSingleCheck ε d κ C

/-- **The constant** in Theorem 7.2 is at most triply exponential in `O (d³ + κ)`. The least admissible `κ` is
logarithmic in `d / ε`. -/
def SingleCheckConstant : Prop :=
  ∃ a : ℕ, ∀ (ε : ℝ) (d κ : ℕ), 0 < ε → ε < 1 → 1 ≤ d → Real.logb 2 (d / ε) + 3 ≤ κ →
    HasSingleCheck ε d κ (2 ^ 2 ^ 2 ^ (a * (d ^ 3 + κ)))

/-- **The question of Gopalan, Vadhan and Zhou**, in their form. One random parity check reads at most `N / d`
positions, and the probability that a word violates it grows in proportion to its distance from the code, up to the
distance `d`. -/
def StrongSoundness : Prop :=
  ∀ d ≥ 1, ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, ∃ (𝒞 : LinearCode F₂ (Position n)) (check : Law (Word n)),
    (d : ℕ) < 𝒞.minDist ∧ redundancy 𝒞 ≤ C * n ∧
    (∀ c ∈ check.support, c ∈ 𝒞.dual ∧ (hammingNorm c : ℝ) ≤ 2 ^ n / d) ∧
    ∀ x, (min (distanceTo 𝒞 x) d : ℕ) / (64 * d : ℝ) ≤ check.pr fun c => c ⬝ᵥ x = 1

/-! ## A random walk on the parity checks (Section 8) -/

/-- **Theorem 8.1.** Majority is Stablest holds on a space `V` of only `N ^ C` words of length `N = 2 ^ n`, with the
noise `𝒟`. -/
def MajorityIsStablestOnChecks : Prop :=
  ∀ ρ ε : ℝ, 0 < ρ → ρ < 1 → 0 < ε → ∃ C : ℕ, ∃ τ > (0 : ℝ), ∃ d ≥ 1, ∃ᶠ n : ℕ in atTop,
    ∃ (V : LinearCode F₂ (Position n)) (𝒟 : Law V),
      -- Both are invariant under translations.
      TranslationInvariant V ∧ (∀ t, (𝒟.map fun c => translate t c.1) = 𝒟.map fun c => c.1) ∧
      -- (a)
      1 ∈ V ∧ Nat.card V ≤ (2 ^ n) ^ C ∧ (2 * d : ℕ) < V.dual.minDist ∧
      -- (b)
      (∀ z, (𝒟.pr fun c => c.1 z = 1) = (1 - ρ) / 2) ∧
      -- (c)
      ∀ A : V → ℝ, (∀ f, A f ∈ Set.Icc 0 1) → (∀ z, lowInfluence d A z ≤ τ) →
        ((unif V).ex fun f => 𝒟.ex fun c => A f * A (f + c)) ≤ gaussianStability ρ ((unif V).ex A) + ε

end TestableCodes
