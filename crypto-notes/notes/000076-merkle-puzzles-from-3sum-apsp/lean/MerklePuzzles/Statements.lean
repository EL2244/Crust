import MerklePuzzles.Definitions.Security
import MerklePuzzles.Definitions.Construction
import Shared.LinearAlgebra.Definitions.Tensors

/-!
# What is proved

Numbers refer to the paper. The exponent `τ` is the assumed hardness of the worst case, and `E` is the security
exponent. In each statement, one protocol serves for all the problems listed and for all sizes `c` of their numbers.

Only the last section, which names the protocol, depends on the definitions in `Construction`.
-/

noncomputable section
namespace MerklePuzzles
open Set Filter

/-! ## 3SUM and 3XOR -/

def sumExponent (τ : ℝ) : ℝ := (5 * τ - 8) / (τ - 1)

/-- **Theorem 11.2** and Remark 11.6, for 3SUM. -/
def FromThreeSum : Prop :=
  ∀ τ E : ℝ, 7 / 4 < τ → τ < 2 → 1 ≤ E → E < sumExponent τ →
    GivesKeyExchange id (range threeSum) τ E ∧ GivesOneWayFunction id (range threeSum) τ E

/-- **Theorem 11.2** and Remark 11.6, for 3XOR. -/
def FromThreeXor : Prop :=
  ∀ τ E : ℝ, 7 / 4 < τ → τ < 2 → 1 ≤ E → E < sumExponent τ →
    GivesKeyExchange id (range threeXor) τ E ∧ GivesOneWayFunction id (range threeXor) τ E

/-! ## Shortest paths, cliques and cuts -/

/-- The exponent of matrix multiplication over the rationals. -/
def ω : ℝ := Shared.matMulExponent ℚ

def triangleExponent (τ : ℝ) : ℝ := 3 / 2 - (3 - τ) * (6 - ω) / (2 * (τ - ω))

def cliqueExponent (γ : ℝ) : ℝ := 2 - 2 * (1 - γ) * (6 - ω) / (3 * γ - ω)

def triangleProblems : Set (ℕ → Problem) :=
  range (zeroWeightClique 3) ∪ range allEdgesTriangle ∪ range minPlusProduct ∪ range shortestPaths

def cutProblems : Set (ℕ → Problem) :=
  range exactWeightCSP ∪ range maxWeightCSP ∪ range exactWeightCut ∪ range maxCut

/-- **Theorem 12.3,** and the one-way function that follows its proof. -/
def FromShortestPaths : Prop :=
  ∀ τ E : ℝ, (18 - 2 * ω) / (7 - ω) < τ → τ < 3 → 1 ≤ E → E < triangleExponent τ →
    GivesKeyExchange id triangleProblems τ E ∧ GivesOneWayFunction id triangleProblems τ E

/-- **Theorem 12.4.** -/
def FromCliques : Prop :=
  ∀ (k : ℕ) (γ E : ℝ), 6 ≤ k → 3 ∣ k → (12 - ω) / (15 - 2 * ω) < γ → γ < 1 → 1 ≤ E → E < cliqueExponent γ →
    GivesKeyExchange id (range (zeroWeightClique k)) (γ * k) E

/-- **Theorem 12.5.** The scale is `2 ^ N`, so the assumed hardness is `2 ^ (γ N)`. -/
def FromCuts : Prop :=
  ∀ γ E : ℝ, (12 - ω) / (15 - 2 * ω) < γ → γ < 1 → 1 ≤ E → E < cliqueExponent γ →
    GivesKeyExchange (2 ^ ·) cutProblems γ E

/-- **The last sentence of Theorem 12.5.** Against circuits, it is enough to assume hardness for deterministic ones. -/
def FromCutsWithoutCoins : Prop :=
  ∀ γ E : ℝ, (12 - ω) / (15 - 2 * ω) < γ → γ < 1 → 1 ≤ E → E < cliqueExponent γ →
    ∃ (l : ℕ → ℕ) (protocol : ∀ N, Protocol (BitString (l N)) (BitString (l N)) (BitString (l N))),
    ∃ μ > 0, HasGap (2 ^ ·) protocol cutProblems γ μ E ∧ ∃ x > (0 : ℝ),
      let M (N : ℕ) : ℝ := (2 ^ N : ℕ) ^ μ
      ∀ P ∈ cutProblems, ∀ᶠ N : ℕ in atTop, ¬ (P N).SolvedWithoutCoins (2 ^ (γ * N)) →
        ∀ eve, InSize eve (M N ^ E) → (protocol N).advantage eve < M N ^ (-x)

/-! ## The claims of Part I

The numbers for graphs use the published bound `ω ≤ 2.372` of Alman, Duan, Vassilevska Williams, Xu, Xu and Zhou.
It appears as a hypothesis wherever it is used. -/

/-- **Theorem 1.1,** with the one-way function. -/
def PolynomialGap : Prop :=
  (∀ τ : ℝ, 7 / 4 < τ →
    ∃ E > 1, GivesKeyExchange id (range threeSum) τ E ∧ GivesOneWayFunction id (range threeSum) τ E) ∧
  (ω ≤ 2.372 → ∀ τ : ℝ, 2.865 ≤ τ →
    ∃ E > 1, GivesKeyExchange id (range shortestPaths) τ E ∧ GivesOneWayFunction id (range shortestPaths) τ E)

/-- **Table 1.** Each pair is a hardness `τ` and the bound on `E`. -/
def TableOfExponents : Prop :=
  (∀ τ bound : ℝ, (τ, bound) ∈ [(1.751, 1.005), (1.8, 1.25), (1.9, 1.66)] →
    ∀ E < bound, GivesKeyExchange id (range threeSum) τ E) ∧
  (ω ≤ 2.372 → ∀ τ bound : ℝ, (τ, bound) ∈ [(2.865, 1.003), (2.9, 1.15), (2.95, 1.34)] →
    ∀ E < bound, GivesKeyExchange id (range shortestPaths) τ E)

/-- **Section 4.** There is a gap if cliques need time `n ^ (0.939 k)`, or if Max-Cut needs time `2 ^ (0.939 N)`. -/
def GapFromCliquesAndCuts : Prop :=
  ω ≤ 2.372 → ∃ E > 1,
    (∀ k : ℕ, 6 ≤ k → 3 ∣ k → GivesKeyExchange id (range (zeroWeightClique k)) (0.939 * k) E) ∧
    GivesKeyExchange (2 ^ ·) (range maxCut) 0.939 E

/-! ## The protocol is Merkle's

The size `N ^ σ` of the tables is ours to choose, and the parties' cost `M = N ^ μ` is barely more than that of writing
a table down. There is a gap whenever both steps of the reduction, the count and the listing, are faster than the
assumed hardness. These are the last two hypotheses of the next two statements. -/

/-- **Section 3.** With arrays of length `r = N ^ σ`, counting costs `N r³` and listing costs `(N / r)² M ^ E`. -/
def MerkleFromSums : Prop :=
  ∀ (σ : ℚ) (τ μ E : ℝ), 0 < σ → σ < 1 → σ < μ → 1 ≤ E → 1 + 3 * σ < τ → 2 * (1 - σ) + μ * E < τ →
    (∃ protocol, Implements id protocol (xorProtocol σ) ∧ HasGap id protocol (range threeXor) τ μ E) ∧
    (∃ protocol, Implements id protocol (sumProtocol σ) ∧ HasGap id protocol (range threeSum) τ μ E)

/-- **Section 4.** With parts of `b = N ^ σ` vertices, counting costs `b⁶ (N / b) ^ ω` and listing costs
`(N / b)³ M ^ E`. -/
def MerkleFromShortestPaths : Prop :=
  ∀ (σ : ℚ) (τ μ E : ℝ), 0 < σ → σ < 1 → 2 * σ < μ → 1 ≤ E → 6 * σ + ω * (1 - σ) < τ → 3 * (1 - σ) + μ * E < τ →
    ∃ protocol, Implements id protocol (triangleProtocol σ) ∧ HasGap id protocol triangleProblems τ μ E

/-- **Theorems 11.2 and 12.3, with the protocol named.** Merkle's protocol reaches every security exponent that these
theorems allow, on tables of a size that depends on `τ` and `E`. -/
def MerkleAtEveryExponent : Prop :=
  (∀ τ E : ℝ, 7 / 4 < τ → τ < 2 → 1 ≤ E → E < sumExponent τ → ∃ (σ : ℚ) (μ : ℝ), 0 < σ ∧ σ < μ ∧
    (∃ protocol, Implements id protocol (xorProtocol σ) ∧ HasGap id protocol (range threeXor) τ μ E) ∧
    (∃ protocol, Implements id protocol (sumProtocol σ) ∧ HasGap id protocol (range threeSum) τ μ E)) ∧
  (∀ τ E : ℝ, (18 - 2 * ω) / (7 - ω) < τ → τ < 3 → 1 ≤ E → E < triangleExponent τ →
    ∃ (σ : ℚ) (μ : ℝ), 0 < σ ∧ 2 * σ < μ ∧
      ∃ protocol, Implements id protocol (triangleProtocol σ) ∧ HasGap id protocol triangleProblems τ μ E)

/-- **The headline.** Merkle's protocol on arrays of length about `N ^ 0.297` works in time `M = N ^ 0.2971`. If every
program for 3SUM needs time `N ^ 1.9` on some inputs of each large size, then the protocol takes time `M ^ 1.66` to
break. -/
def Headline : Prop :=
  let M (N : ℕ) : ℝ := N ^ (0.2971 : ℝ)
  ∃ protocol, Implements id protocol (sumProtocol 0.297) ∧ Works id protocol M ∧ ∃ x > (0 : ℝ),
    (∃ c, ∀ A : ∀ N, (threeSum c N).Input → Law (threeSum c N).Output,
      InTime id A (· ^ (1.9 : ℝ)) → ∀ᶠ N in atTop, ¬ (threeSum c N).SolvedBy (A N)) →
    ∀ eve, InTime id eve (M · ^ (1.66 : ℝ)) → ∀ᶠ N in atTop, (protocol N).advantage (eve N) < M N ^ (-x)

/-- **The same for shortest paths.** On graphs with parts of about `n ^ 0.159` vertices the protocol works at the cost
`M = n ^ 0.3181`, and the hardness `n ^ 2.95` gives the security exponent 1.34. -/
def HeadlineForPaths : Prop :=
  ω ≤ 2.372 → ∃ protocol, Implements id protocol (triangleProtocol 0.159) ∧
    HasGap id protocol (range shortestPaths) 2.95 0.3181 1.34

/-- **Section 5: the gap is no larger than Merkle's.** Eve can try all `r²` triples, or all `b³` triangles. -/
def ExhaustiveSearch : Prop :=
  ∀ (σ : ℚ) (e : ℝ), 0 < σ →
    (2 * σ < e → BrokenAt id (xorProtocol σ) (· ^ e) ∧ BrokenAt id (sumProtocol σ) (· ^ e)) ∧
    (3 * σ < e → BrokenAt id (triangleProtocol σ) (· ^ e))

end MerklePuzzles
