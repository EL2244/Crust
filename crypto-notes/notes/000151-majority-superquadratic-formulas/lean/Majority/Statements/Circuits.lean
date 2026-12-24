import Majority.Definitions.Circuits

/-!
# Circuits (Part III)
-/

namespace Majority
open Complexity Filter Real

/-- **Theorem 1.3.** A monotone circuit for majority has at least (1/2 - o(1)) n log log n gates. -/
def MonotoneCircuitBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ size : ℕ, InSize .monotone (majority n) size →
    (1 / 2 - ε) * n * logb 2 (logb 2 n) ≤ size

/-- **Theorem 17.1.** The explicit bound, for any threshold k up to the middle, with a gap of ℓ and at most ν NOT
gates. -/
def ThresholdCircuitBound : Prop :=
  ∀ (n k ℓ ν : ℕ) (f : BoolFn (Fin n)) (C : Circuit (Fin n) Unit),
    IsGapThreshold f k ℓ → C.Over andOrNot → negations C ≤ ν → Computes C f →
    let μ : ℕ := max ℓ (2 ^ ν)
    let d := logb 2 (logb 2 (k / μ : ℝ))
    1 ≤ ℓ → 4 * μ ≤ k → 2 * k ≤ n + ℓ → (n - k : ℝ) * (d - 2 * logb 2 d - 10) ≤ C.size

/-- **Theorem 17.2.** The same holds for arbitrary gates of two arguments, if each gate is counted as many times as it
can change along a chain. -/
def AlternationBound : Prop :=
  ∀ (n k ℓ : ℕ) (f : BoolFn (Fin n)) (C : Circuit (Fin n) Unit), IsGapThreshold f k ℓ → C.Over .binary → Computes C f →
    let d := logb 2 (logb 2 (k / ℓ : ℝ))
    1 ≤ ℓ → 4 * ℓ ≤ k → 2 * k ≤ n + ℓ →
      (n - k : ℝ) * (d - 2 * logb 2 d - 10) ≤ ∑ j, (alternation (C.value · j) : ℝ)

/-- **Theorem 17.3(a).** A circuit of linear size for majority, for parity or for negating all inputs has at least
(1/2 - o(1)) log n log* n NOT gates. -/
def LinearSizeNegations : Prop :=
  ∀ c : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (κ : Type) (C : Circuit (Fin n) κ),
    C.Over andOrNot → MajorityParityOrInverter C → C.size ≤ c * n →
    (1 / 2 - ε) * logb 2 n * logStar n ≤ negations C

/-- **Theorem 17.3(b).** If its depth is O(log n), then it has at least n^(1 - O(1 / log* n)) NOT gates. -/
def LogDepthNegations : Prop :=
  ∀ c : ℕ, ∃ c' : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (κ : Type) (C : Circuit (Fin n) κ),
    C.Over andOrNot → MajorityParityOrInverter C → C.size ≤ c * n → C.DepthAtMost (c * Nat.log 2 n) →
    (n : ℝ) ^ (1 - c' / logStar n) ≤ negations C

end Majority
