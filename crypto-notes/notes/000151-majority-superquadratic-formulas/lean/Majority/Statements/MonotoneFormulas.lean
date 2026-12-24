import Majority.Definitions.Formulas
import Shared.Complexity.Definitions.Circuit

/-!
# Monotone formulas (Part I)
-/

namespace Majority
open Complexity Real

/-- **Theorem 1.1.** A monotone formula for majority has at least n^(5/2) / 1500 leaves. -/
def MonotoneFormulaBound : Prop :=
  ∀ n : ℕ, (n : ℝ) ^ (5 / 2 : ℝ) / 1500 ≤ Lmon (majority n)

/-- **Introduction.** The Benaloh–Leichter scheme hands out one value for each leaf of a monotone formula. For majority,
the average party gets at least n^(3/2) / 1500 values, whatever the formula. -/
def AverageShareBound : Prop :=
  ∀ (n : ℕ) (F : DeMorganFormula (Fin n)), F.IsMonotone → F.eval = majority n →
    (n : ℝ) ^ (3 / 2 : ℝ) / 1500 ≤ (F.size / n : ℝ)

/-- **Introduction.** The monotone formulas of size O(n^(1 + √2)) that are quoted in work on secret sharing do not
exist. -/
def QuotedSizeIsImpossible : Prop :=
  ∀ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (1 + √2) < Lmon (majority n)

/-- **Theorem 2.1.** The mean of s_f^(5/2) is at most the monotone formula size, and the total influence is at most that
size to the power 2/5. -/
def SensitivityBound : Prop :=
  ∀ (n : ℕ) (f : BoolFn (Fin n)), Monotone f →
    score (5 / 2) f ≤ Lmon f ∧ totalInfluence f ≤ (Lmon f : ℝ) ^ (2 / 5 : ℝ)

/-- **Section 2.** The reason: the AND or OR of two monotone functions scores no more than the two together. -/
def ScoreIsSubadditive : Prop :=
  ∀ (n : ℕ) (f g : BoolFn (Fin n)), Monotone f → Monotone g →
    score (5 / 2) (fun x => f x && g x) ≤ score (5 / 2) f + score (5 / 2) g ∧
    score (5 / 2) (fun x => f x || g x) ≤ score (5 / 2) f + score (5 / 2) g

/-- **Section 2.** With negations, XOR rules out every exponent above 2. Without them, AND rules out those above
log 6. -/
def TwoVariablesLimitTheExponent : Prop :=
  let xor₂ : BoolFn (Fin 2) := fun x => x 0 ^^ x 1
  let and₂ : BoolFn (Fin 2) := fun x => x 0 && x 1
  (∀ q > (2 : ℝ), L xor₂ < score q xor₂) ∧ ∀ q > logb 2 6, Lmon and₂ < score q and₂

/-- **Corollary 6.4(a).** A monotone circuit for majority, of any size, has depth at least 2.5 log n - 11. -/
def MonotoneDepthBound : Prop :=
  ∀ n size depth : ℕ, InSizeDepth .monotone (majority n) size depth → 2.5 * logb 2 n - 11 ≤ depth

/-- **Corollary 6.4(b).** The threshold k out of n needs n r^(3/2) / 531 leaves, where r = min(k, n - k + 1). -/
def MonotoneThresholdBound : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    let r : ℕ := min k (n - k + 1)
    n * (r : ℝ) ^ (3 / 2 : ℝ) / 531 ≤ Lmon (threshold n k)

/-- **Theorem 7.1.** Monotone formulas shrink with exponent 5/2. -/
def MonotoneShrinkage : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : BoolFn (Fin n)) (p : ℝ), Monotone f → 0 < p → p ≤ 1 →
    (randomRestriction (Fin n) p).ex (fun ρ => Lmon (restrict f ρ)) ≤
      C * (p ^ (5 / 2 : ℝ) * Lmon f + p * (Lmon f : ℝ) ^ (2 / 5 : ℝ))

end Majority
