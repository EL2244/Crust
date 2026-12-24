import WorstCaseLpn.Definitions
import WorstCaseLpn.Definitions.Labels

/-! # The main steps: a hard distribution of matrices, circular security, and the conclusions of Three XORs

The statements of the main theorems do not depend on this file. The idea behind Proposition 8.1, garbling with noisy equations, is
in `Shares/Simulation`, `Shares/Recovery` and `Votes`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

/-- **Lemma 5.6.** If every small randomized circuit fails on some matrix, then one distribution of matrices, with slightly fewer
rows, is hard for all somewhat smaller circuits: their advantage is at most `1 / log² N`. -/
def HardDistribution : Prop := ∀ (P : SparseLPN) (σ' : ℝ), 0 ≤ σ' → σ' < P.σ →
  ∃ c : ℕ, ∀ᶠ u : ℕ in atTop, ∀ K : ℕ, P.Hard (2 ^ u) (2 ^ (K + c * u)) →
    ∃ 𝒜 : Law (Tuples (2 ^ u) ⌈(2 : ℝ) ^ (σ' * u)⌉₊ P.k),
      samples (P.rate (2 ^ u)) 𝒜 ≈[2 ^ K, 1 / (u : ℝ) ^ 2] 𝒜.prod (unif _)

/-- **Proposition 8.1.** Let the problem be hard for `N ^ (1 / c)` to `N = 2 ^ v` unknowns. Then some key is hard to find even
though it computes its own labels, which may have up to `N ^ (1 / c)` bits. -/
def KeyComputesItsLabels : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ∃ c : ℕ, ∀ᶠ v : ℕ in atTop, ∀ K l : ℕ, l ^ c ≤ 2 ^ v →
    (∀ u, v ≤ c * u → u ≤ v → P.Hard (2 ^ u) (2 ^ (K + c * v))) → ∃ n ≤ 2 ^ v, HardPlanted n l (2 ^ (c * v)) (2 ^ K)

/-- **Theorem 5.4 (circular security).** If `L ≤ 2 ^ (y / F)`, and the problem is hard against the size `2 ^ (F (L + y))` for all
`N = 2 ^ u` with `y / F ≤ u ≤ y`, then the hint problem is `(y, L)`-hard. -/
def CircularSecurity : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  ∃ F : ℕ, ∀ᶠ y : ℕ in atTop, ∀ L : ℕ, L ^ F ≤ 2 ^ y →
    (∀ u, y ≤ F * u → u ≤ y → P.Hard (2 ^ u) (2 ^ (F * (L + y)))) → HintIsHard y L

/-- **Corollary 5.5.** So the hint problem inherits polynomial and subexponential hardness. -/
def HintProblemIsHard : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  (P.PolynomiallyHard → ∀ q : ℕ, ∀ᶠ y : ℕ in atTop, HintIsHard y (q * y)) ∧
  (P.SubexponentiallyHard → ∃ r > 0, ∀ᶠ y : ℕ in atTop, HintIsHard y (2 ^ (y / r)))

open ThreeXors.Paper (circuits) in
/-- **Theorem 5.2, with all the conclusions of Theorems 11.1 and 11.2 of Three XORs.** Part (a) adds obfuscators for short inputs,
and part (b) for all circuits. These are perfectly correct, and are families of circuits. Part (b) also adds a polynomial-time
obfuscator with a common random string. -/
def AllConclusions : Prop := ∀ P : SparseLPN, P.ConstantNoise ∨ P.LowNoise →
  (P.PolynomiallyHard → circuits.PolynomialConclusions) ∧ (P.SubexponentiallyHard → circuits.SubexponentialConclusions)

end WorstCaseLpn
