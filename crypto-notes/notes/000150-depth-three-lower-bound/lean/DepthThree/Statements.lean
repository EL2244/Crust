import DepthThree.Definitions
import Shared.Complexity.Definitions.RandomRestriction

/-!
# The theorems of the paper
-/

noncomputable section

namespace DepthThree

open Complexity ProofSystems Filter Real

/-! ## The three theorems of the introduction -/

/-- **Theorem 1.1.** The smallest depth-three circuit of an explicit cubic polynomial has between
`2^((1 - o(1)) √(n log n) / 500)` and `2^((1 + o(1)) √(n log n))` gates. -/
def MainTheorem : Prop :=
  ∃ f, IsExplicitCubic f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (2 : ℝ) ^ ((1 - ε) * √(n * logb 2 n) / 500) ≤ size 3 (f n) ∧
    size 3 (f n) ≤ (2 : ℝ) ^ ((1 + ε) * √(n * logb 2 n))

/-- **Theorem 1.2,** with the upper bound at the end of Section 11. At every depth `D ≥ 3`, the smallest circuit of an
explicit cubic polynomial has `2^Θ((n log n)^(1/(D-1)))` gates. -/
def EveryDepth : Prop :=
  ∀ D : ℕ, 3 ≤ D → ∃ f, IsExplicitCubic f ∧ ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (2 : ℝ) ^ (c * (n * logb 2 n) ^ (1 / (D - 1) : ℝ)) ≤ size D (f n) ∧
    size D (f n) ≤ (2 : ℝ) ^ (C * (n * logb 2 n) ^ (1 / (D - 1) : ℝ))

/-- **Theorem 1.3.** The middle coefficient in a product of three polynomials needs `2^Ω(√(n log n))` gates at depth
three. -/
def ProductOfThree : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
    let n : ℝ := 4 * b - 1
    (2 : ℝ) ^ (c * √(n * logb 2 n)) ≤ size 3 (tripleProduct b)

/-! ## What lies behind them -/

/-- **Lemma 7.1 (width reduction).** The correlation of any function with CNFs of width `k` is at most twice its mean
correlation with CNFs of width less than `j` after a random restriction, which leaves each variable free with
probability `p`. The quantity that is averaged is the paper's `μ_{j-1}(g, ρ)`, by `cnfCorrelation_fill`. -/
def WidthReduction : Prop :=
  ∀ (m k j : ℕ) (p : ℝ) (g : (Fin m → Bool) → ℝ), 0 < p → p < 1 → 2 ≤ j → 2 * exp 1 * k * (p / (1 - p)) ≤ j →
    cnfCorrelation k g ≤ 2 * (randomRestriction (Fin m) p).ex fun ρ => cnfCorrelation (j - 1) fun x => g (ρ.fill x)

/-- **Theorem 6.2.** For nearly all coefficients `a`, the function `f_{m,r}(a, ·)` has an exponentially small
correlation with every CNF whose clauses are no longer than `(log r) / 50` groups. -/
def CorrelationBound : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, r ≤ (m : ℝ) ^ (0.52 : ℝ) →
    1 - (2 : ℝ) ^ (-(r : ℝ) ^ (1.9 : ℝ) / 20000) ≤ (unif (Pair r → 𝔽₂)).pr fun a =>
      ∀ (k : ℕ) (F : CNF (Fin m)), F.WidthAtMost k → k * r ≤ m * logb 2 r / 50 →
        correlation (sign fun x => formOfParities m r (Sum.elim a x)) F.Holds ≤ (2 : ℝ) ^ (-(r : ℝ) / 500)

/-- **Proposition 10.3.** The bounds of Theorem 1.1, for the quadratic form in about `√(m log m)` parities. -/
def SizeOfForm : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    let s := ⌈√(m * logb 2 m) / 500⌉₊
    let f := formOfParities m (500 * (s + 4))
    2 ^ s < size 3 f ∧ size 3 f ≤ (2 : ℝ) ^ ((1 + ε) * √(m * logb 2 m))

end DepthThree
