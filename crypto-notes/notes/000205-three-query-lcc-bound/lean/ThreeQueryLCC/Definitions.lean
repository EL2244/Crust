import Shared.Algebra.Codes.ReedMullerDefs
import Shared.Cryptography.Definitions.Queries

/-!
# Locally correctable codes

A word is a function from a finite set `ι` of positions to an alphabet `A`, and a code is a set of words.

A `QueryAlg ι A A` is a decision tree: it reads positions of a word one at a time, chooses each position in the light of
the earlier answers, and outputs a symbol. A randomized algorithm is a probability distribution (`Law`) on such trees.
Only its queries are counted.

A `Law` has finite support, and `AtMost q` bounds the queries on every word. `IsLCCWithAnyCoins` drops both
conventions. Over a finite alphabet the two definitions agree (`AnyCoinsWillDo`), and the one bound that covers
infinite alphabets, Theorem 1.4, is stated for the wider one.
-/

noncomputable section

namespace ThreeQueryLCC

open Cryptography (QueryAlg)

variable {ι A : Type}

/-- The logarithm to base two. -/
scoped notation "log₂" => Real.logb 2

/-- **Definition 1.1.** `C` is a `(q, ρ, ε)`-locally correctable code. For every position `i` there is a randomized
algorithm with at most `q` queries. Given any word `y` that differs from a codeword `x` in at most a fraction `ρ` of the
positions, it outputs `x i` with probability at least `1 - ε`. -/
def IsLCC [Fintype ι] [DecidableEq A] (q : ℕ) (ρ ε : ℝ) (C : Set (ι → A)) : Prop :=
  ∀ i, ∃ corrector : Law (QueryAlg ι A A),
    (∀ T ∈ corrector.support, T.AtMost q) ∧
    ∀ x ∈ C, ∀ y, hammingDist x y ≤ ρ * Fintype.card ι → 1 - ε ≤ corrector.pr fun T => T.run y = x i

open MeasureTheory in
/-- **Definition 1.1** for correctors whose coins come from any probability space. The corrector has to keep to `q`
positions only on the words `y` that are close to a codeword, and it may read a position again. -/
def IsLCCWithAnyCoins [Fintype ι] [DecidableEq ι] [DecidableEq A] (q : ℕ) (ρ ε : ℝ) (C : Set (ι → A)) : Prop :=
  ∀ i, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (coins : Measure Ω) (_ : IsProbabilityMeasure coins)
    (T : Ω → QueryAlg ι A A), ∀ x ∈ C, ∀ y, hammingDist x y ≤ ρ * Fintype.card ι →
      (∀ ω, ((T ω).asked y).toFinset.card ≤ q) ∧
      MeasurableSet {ω | (T ω).run y = x i} ∧ 1 - ε ≤ coins.real {ω | (T ω).run y = x i}

/-- The number of bits that a code over a finite alphabet stores. -/
def bits (C : Set (ι → A)) : ℝ := log₂ (Nat.card C)

/-- The success probability `1 - ε` is better than that of guessing a symbol of `A`. If `A` is infinite, then
`1 / Nat.card A` is `0`, so any positive success probability will do. -/
def BeatsGuessing (A : Type) (ε : ℝ) : Prop := 1 / (Nat.card A : ℝ) < 1 - ε

end ThreeQueryLCC
