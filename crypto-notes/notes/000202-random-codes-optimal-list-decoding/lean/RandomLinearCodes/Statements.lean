import RandomLinearCodes.Definitions

/-!
# Statements

First what a random linear code achieves, and then what no code can improve on. The field `F` has `q = card F` elements,
and a random linear code of rate `R` has dimension `k = R n`, a positive integer. All quotients and differences are in `ℝ`.
-/

noncomputable section

open Filter Real Topology
open Fintype (card)

namespace RandomLinearCodes

/-- Average-radius list decoding, which the upper bounds provide, implies list decoding, which the lower bounds limit. -/
def AverageRadiusIsStronger : Prop :=
  ∀ (A : Type) [DecidableEq A] (n L : ℕ) (C : Set (Fin n → A)) (δ : ℝ),
    0 < n → AvgRadiusDecodable C δ L → Code.ListDecodable C δ L

/-! ## Random linear codes -/

/-- **Theorem 1.1.** Over any field of size at least `10^(1/ε)`, a random linear code comes within `ε` of the generalized
Singleton bound for all the list sizes up to `ε n / 60` at once, and for all list sizes if `n ≥ (120 / ε)²`. -/
def OneAlphabetForAllLists : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (R ε : ℝ),
    0 < k → k = R * n → 0 < ε → ε < 1 - R → 10 ^ (1 / ε) ≤ (card F : ℝ) →
    1 - 2 ^ (-n / 15 : ℝ) ≤ (randomLinearCode F n k).pr fun C =>
      ∀ L : ℕ, 1 ≤ L → (L ≤ ε * n / 60 ∨ (120 / ε) ^ 2 ≤ n) →
        AvgRadiusDecodable (C : Set (Fin n → F)) (L / (L + 1) * (1 - R - ε)) L

/-- **Corollary 1.2.** Within `ε` of capacity, when a fraction `η` of the gap pays for the finite alphabet and the rest
for the finite list. -/
def NearCapacity : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k L : ℕ) (R ε η : ℝ),
    0 < k → k = R * n → 0 < ε → ε < 1 - R → 0 < η → η < 1 →
    L = ⌈(1 - R - ε) / ((1 - η) * ε)⌉₊ → 10 ^ (1 / (η * ε)) ≤ (card F : ℝ) → 60 * L / (η * ε) ≤ n →
    1 - 2 ^ (-n / 15 : ℝ) ≤ (randomLinearCode F n k).pr fun C =>
      AvgRadiusDecodable (C : Set (Fin n → F)) (1 - R - ε) L

/-- **The result of the title** (the last row of the table): within `ε` of capacity, lists of size `O(1/ε)` together with
symbols of `O(1/ε)` bits. At a fixed rate both are optimal up to constant factors, by `ListsMustBeLong` and
`SymbolsMustBeLong` below. -/
def BothAtOnce : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (R ε : ℝ),
    0 < k → k = R * n → 0 < ε → ε < 1 - R → 100 ^ (1 / ε) ≤ (card F : ℝ) → 240 / ε ^ 2 ≤ n →
    1 - 2 ^ (-n / 15 : ℝ) ≤ (randomLinearCode F n k).pr fun C =>
      Code.ListDecodable (C : Set (Fin n → F)) (1 - R - ε) ⌈2 / ε⌉₊

/-- **Corollary 1.3.** When only a fraction `γ` of the symbols arrive intact: rate `Ω(γ)`, lists of size `O(1/γ)`, and an
alphabet of size polynomial in `1/γ`. -/
def HighNoise : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (R γ : ℝ),
    0 < k → k = R * n → 0 < γ → γ < 1 → R ≤ γ / 3 → (5 / γ) ^ 9 ≤ card F → 81 / γ ^ 2 ≤ n →
    1 - 2 ^ (-(3 * γ * n / 4)) ≤ (randomLinearCode F n k).pr fun C =>
      AvgRadiusDecodable (C : Set (Fin n → F)) (1 - γ) ⌊3 / γ⌋₊

/-- **Theorem 4.1.** The bound over an arbitrary finite field, from which the four results above follow. -/
def GeneralBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k L : ℕ) (R ε : ℝ),
    0 < k → k = R * n → 0 < ε → ε < 1 - R → 1 ≤ L →
    1 - min 9.16 (16 ^ binaryEntropy (R + ε)) ^ n * (card F : ℝ) ^ (L - ε * n) ≤ (randomLinearCode F n k).pr fun C =>
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → AvgRadiusDecodable (C : Set (Fin n → F)) (ℓ / (ℓ + 1) * (1 - R - ε)) ℓ

/-- For comparison, a *completely random code*, which draws the codeword of each message independently, also has lists of size
`O(1/ε)` with symbols of `O(1/ε)` bits. The list consists of messages, so a codeword that is drawn twice counts twice.
Hence, for `ε ≤ 1 - R`, no word is drawn more than `4/ε` times, and the rate is `R - o(1)`. -/
def CompletelyRandomCodes : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] [DecidableEq A] (n k : ℕ) (R ε : ℝ),
    0 < k → k = R * n → 0 < ε → 4 ^ (1 / ε) ≤ (card A : ℝ) →
    1 - (card A : ℝ) ^ (-n : ℝ) ≤ (unif ((Fin k → A) → Fin n → A)).pr fun encode =>
      ∀ y, {x | relDist (encode x) y ≤ 1 - R - ε}.ncard ≤ ⌊4 / ε⌋₊

/-! ## No code does much better -/

/-- **The generalized Singleton bound (1.1)** of Shangguan and Tamo, with an explicit `o(1)` once `R n ≥ L`. -/
def GeneralizedSingleton : Prop :=
  ∀ (n q L : ℕ) (R δ : ℝ), 0 < R → L ≤ R * n → CodeExists n q R δ L → δ < L / (L + 1) * (1 - R) + (L + 1) / n

/-- **The lower bound of Alrabiah, Guruswami and Li,** by which the exponential in Theorem 1.1 cannot be removed. At a fixed
rate and list size `L ≥ 2`, every long code within `ε` of the generalized Singleton bound has symbols of `Ω(1/ε)` bits. -/
def AlphabetMustBeExponential : Prop :=
  ∀ (L : ℕ) (R : ℝ), 2 ≤ L → 0 < R → R < 1 → ∃ β > (0 : ℝ), ∀ ε > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ q, CodeExists n q R (L / (L + 1) * (1 - R - ε)) L → β / ε ≤ logb 2 q

/-- Within `ε` of capacity, every long code has lists of size `Ω(1/ε)`, whatever its alphabet. -/
def ListsMustBeLong : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ε < 1 - R →
    ∀ᶠ n : ℕ in atTop, ∀ q L, CodeExists n q R (1 - R - ε) L → (1 - R - ε) / ε ≤ L

/-- Within `ε` of capacity, every long code has symbols of `Ω(1/ε)` bits, unless its lists are exponential in `n`. -/
def SymbolsMustBeLong : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ε < 1 - R → ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ q L, CodeExists n q R (1 - R - ε) L → (L : ℝ) ≤ 2 ^ (c * n) → R * (1 - R - ε) / ε ≤ logb 2 q

/-- **Proposition 5.1,** the volume bound, for list sizes `L n = 2^o(n)`. -/
def VolumeBound : Prop :=
  ∀ (q : ℕ) (R ε ρ : ℝ) (L : ℕ → ℕ), 0 < R → 0 < ε → ρ = R + ε → ρ < 1 →
    (fun n => logb 2 (L n)) =o[atTop] (fun n => (n : ℝ)) → (∃ᶠ n in atTop, CodeExists n q R (1 - ρ) (L n)) →
    1 / ρ < q ∧ max (ρ * logb 2 (1 / ρ)) (binaryEntropy ρ - 2 / q) ≤ ε * logb 2 q

/-- The three limits of Section 1.3, which `HighNoise` matches up to constant factors in `R`, `L` and `log q`. -/
def HighNoiseLimits : Prop :=
  ∀ (L : ℕ) (R γ : ℝ), 0 < R → 0 < γ → γ < 1 →
    ∀ᶠ n : ℕ in atTop, ∀ q, CodeExists n q R (1 - γ) L → R < γ ∧ 1 / γ - 1 ≤ L ∧ 1 / γ < q

/-! ## The constant in the number of bits (end of Section 5) -/

/-- As `ε → 0`, every long code needs `(1 - o(1)) h(R) / ε` bits per symbol, unless its lists are exponential in `n`. -/
def BitsNeeded : Prop :=
  ∀ R β : ℝ, 0 < R → R < 1 → β < binaryEntropy R → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ q L, CodeExists n q R (1 - R - ε) L → (L : ℝ) ≤ 2 ^ (c * n) → β / ε ≤ logb 2 q

/-- As `ε → 0`, `(4/η + o(1)) h(R) / ε` bits per symbol are enough for a long random linear code to have the list size of
Corollary 1.2, with probability tending to 1. The dimension is rounded up, so that `R` need not be rational. -/
def BitsSufficient : Prop :=
  ∀ R η β : ℝ, 0 < R → R < 1 → 0 < η → η < 1 → 4 / η * binaryEntropy R < β → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ p < (1 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], β / ε ≤ logb 2 (card F) →
      p ≤ (randomLinearCode F n ⌈R * n⌉₊).pr fun C =>
        AvgRadiusDecodable (C : Set (Fin n → F)) (1 - R - ε) ⌈(1 - R - ε) / ((1 - η) * ε)⌉₊

/-! ## Rate 1/2 with 45% errors -/

/-- A random linear code has lists of 18 with symbols of 133 bits, from length 43,200 on. -/
def ExampleAchieved : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ), n = 2 * k → card F = 2 ^ 133 → 43200 ≤ n →
    1 - 2 ^ (-n / 15 : ℝ) ≤ (randomLinearCode F n k).pr fun C => AvgRadiusDecodable (C : Set (Fin n → F)) 0.45 18

/-- No long code has lists below 9, or subexponential lists with symbols below 19.85 bits. -/
def ExampleLimits : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q L, CodeExists n q (1 / 2) 0.45 L →
    9 ≤ L ∧ ((L : ℝ) ≤ 2 ^ (c * n) → 19.85 ≤ logb 2 q)

end RandomLinearCodes
