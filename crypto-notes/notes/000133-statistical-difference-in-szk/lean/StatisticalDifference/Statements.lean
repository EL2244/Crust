import StatisticalDifference.Definitions
import StatisticalDifference.Definitions.Oracles

/-!
# Statistical Difference is in SZK for all constant thresholds

The results of the paper. Nothing is assumed: the theorems of Sahai and Vadhan and of Goldreich and Vadhan, which the paper
quotes, are proved too. A natural number in the input of an algorithm is written in unary.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-! ## Constant thresholds (Sections 1 to 3) -/

/-- **Theorem 1.1.** For all constants `α > β`, Statistical Difference is in SZK. -/
def ConstantThresholds : Prop := ∀ (α β : ℝ) (gap : β < α), (statisticalDifference α β gap).InSZK

/-- **Theorem 1.1**, second part. If `β > 0` and `α < 1`, it is complete: a problem is in SZK exactly if it reduces to it. -/
def Completeness : Prop :=
  ∀ (α β : ℝ) (gap : β < α), 0 < β → α < 1 → ∀ (ι : Type) [Coded ι] (A : PromiseProblem ι),
    A.InSZK ↔ A.ReducesTo (statisticalDifference α β gap)

/-- Polarization, in polynomial time, for all constant thresholds. -/
def ConstantPolarization : Prop := ∀ (α β : ℝ) (gap : β < α), (statisticalDifference α β gap).Polarizable

/-- The idea of the proof: one rational combination of mutual informations, at dyadic noise levels, approximates the distance of
every pair of distributions. -/
def DistanceFromInformations : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (w : Fin K → ℚ) (ρ : Fin K → ℝ), (∀ j, ∃ a t : ℕ, a ≤ 2 ^ t ∧ ρ j = a / 2 ^ t) ∧
    ∀ (Y : Type) (P : F2 → Law Y), |∑ j, w j * information P (ρ j) - statDist (P 0) (P 1)| ≤ ε

/-- **Section 2.3.** For the thresholds 0.6 and 0.4, two mutual informations are enough. -/
def TwoInformations : Prop :=
  ∀ (Y : Type) (P : F2 → Law Y),
    (0.6 ≤ statDist (P 0) (P 1) → 1.184 ≤ 35 * information P (1 / 2) - 4 * information P 1) ∧
    (statDist (P 0) (P 1) ≤ 0.4 → 35 * information P (1 / 2) - 4 * information P 1 ≤ 1.1)

/-- They give an oblivious reduction to Entropy Difference with 1170 samples on each side. -/
def AboutAThousandSamples : Prop := HasObliviousReduction 0.6 0.4 1170

/-- **Section 2.5.** For all constant thresholds there is an oblivious reduction, with a constant number of samples. -/
def ObliviousReduction : Prop := ∀ α β : ℝ, β < α → ∃ t, HasObliviousReduction α β t

/-! ## Provers that send a few bits (Section 4) -/

/-- **Theorem 4.1.** A two-message proof with a reply of constant length and any constant margin puts a problem in SZK. -/
def LaconicProofs : Prop :=
  ∀ (ι : Type) [Coded ι] (A : PromiseProblem ι) (k : ℕ) (α β : ℝ), β < α → HasLaconicProof A k α β → A.InSZK

/-- SZK is exactly the class of problems that have such a proof with error at most 1/3. -/
def LaconicCharacterization : Prop :=
  ∀ (ι : Type) [Coded ι] (A : PromiseProblem ι), A.InSZK ↔ ∃ k, HasLaconicProof A k (2 / 3) (1 / 3)

/-- A reply of constant length can be replaced by a single bit, with soundness error close to 1/2. -/
def OneBitSuffices : Prop :=
  ∀ (ι : Type) [Coded ι] (A : PromiseProblem ι) (k : ℕ) (α β : ℝ), β < α → HasLaconicProof A k α β →
    ∀ ε : ℝ, 0 < ε → HasLaconicProof A 1 (1 - ε) (1 / 2 + ε)

/-! ## The cost of a small gap (Sections 5.1 and 6)

`PolyTimeIn T f` says that one machine computes `f x` in time polynomial in the length of `x` and in `T x`. -/

/-- **Theorem 5.1.** One algorithm, which is given the thresholds, reduces Statistical Difference to Entropy Difference in time
`2 ^ O(R) · poly(n, 1 / (α - β))`. -/
def Reduction : Prop :=
  ∃ f : Thresholds × CircuitPair → CircuitPair, PolyTimeIn (fun x => x.1.cost) f ∧
    ∀ (t : Thresholds) (C : CircuitPair),
      (t.α ≤ C.distance → 1 ≤ (f (t, C)).entropyGap) ∧ (C.distance ≤ t.β → (f (t, C)).entropyGap ≤ -1)

/-- **Corollary 5.2.** One algorithm polarizes, to an error of `2⁻ᵏ`, within the same time. -/
def Polarization : Prop :=
  ∃ f : Thresholds × CircuitPair × ℕ → CircuitPair, PolyTimeIn (fun x => x.1.cost) f ∧
    ∀ (t : Thresholds) (C : CircuitPair) (k : ℕ),
      (t.α ≤ C.distance → 1 - 1 / 2 ^ k ≤ (f (t, C, k)).distance) ∧ (C.distance ≤ t.β → (f (t, C, k)).distance ≤ 1 / 2 ^ k)

/-- **Corollary 5.3.** The problem stays in SZK as long as `R = O(log n)`. -/
def ShrinkingGap : Prop :=
  ∀ t : ℕ → Thresholds, PolyTime t →
    let α (n : ℕ) : ℝ := (t n).α
    let β (n : ℕ) : ℝ := (t n).β
    NoticeableGap α β → (Logarithmic fun n => R (α n) (β n)) →
      (statisticalDifferenceByLength α β fun n => Rat.cast_lt.2 (t n).gap).InSZK

/-- In particular, it does so whenever `α - β = Ω(1 / log n)`. -/
def LogarithmicGap : Prop :=
  ∀ t : ℕ → Thresholds, PolyTime t →
    let α (n : ℕ) : ℝ := (t n).α
    let β (n : ℕ) : ℝ := (t n).β
    (Logarithmic fun n => 1 / (α n - β n)) → (statisticalDifferenceByLength α β fun n => Rat.cast_lt.2 (t n).gap).InSZK

/-- Thresholds `1/2 ± ε(n)` with `ε(n) = Ω(1 / log n)` need not be rational or computable. -/
def NearOneHalf : Prop :=
  ∀ (ε : ℕ → ℝ) (gap : ∀ n, 1 / 2 - ε n < 1 / 2 + ε n), (Logarithmic fun n => 1 / ε n) →
    (statisticalDifferenceByLength (1 / 2 + ε ·) (1 / 2 - ε ·) gap).InSZK

/-! ## Black boxes: the cost is exponential in `R` (Section 7) -/

/-- There is a black-box reduction with `q = 2 ^ O(R) · poly(1 / (α - β))` queries and outputs of length `O(q m)`. -/
def BlackBoxReduction : Prop :=
  ∃ c : ℕ, ∀ (t : Thresholds) (m : ℕ),
    let q := (t.cost + 1) ^ c
    HasBlackBoxReduction t.α t.β m q (q * (m + 1))

/-- There is a black-box polarization with `2 ^ O(R) · poly(m, k, 1 / (α - β))` queries and bits of output. -/
def BlackBoxPolarization : Prop :=
  ∃ c : ℕ, ∀ (t : Thresholds) (m k : ℕ),
    let q := (t.cost + m + k + 1) ^ c
    HasBlackBoxPolarization t.α t.β (1 / 2 ^ k) m q q

/-- **Theorem 7.2.** Let `N = 2 ^ (m / 16)`. If the gap is at least `1 / N`, then every black-box reduction with at most `N`
bits of output makes `2 ^ Ω(R)` queries, or `N` of them. -/
def ReductionLowerBound : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (α β : ℝ) (q ℓ : ℕ),
    let N : ℝ := 2 ^ (m / 16 : ℝ)
    0 ≤ β → α ≤ 1 → 1 / N ≤ α - β → ℓ ≤ N → HasBlackBoxReduction α β m q ℓ → min (2 ^ (R α β / 128) / 3) N ≤ q

/-- So does every black-box polarization, even to the thresholds 2/3 and 1/3. The paper leaves the constant factor unnamed. -/
def PolarizationLowerBound : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (α β : ℝ) (q ℓ : ℕ),
    let N : ℝ := 2 ^ (m / 16 : ℝ)
    0 ≤ β → α ≤ 1 → 1 / N ≤ α - β → ℓ ≤ N → HasBlackBoxPolarization α β (1 / 3) m q ℓ → min (2 ^ (R α β / 128) / 300) N ≤ q

/-! ## Relative to an oracle, `1 / log n` is the limit (Section 5.2) -/

/-- **Corollary 5.4.** If `R / log n` is unbounded, then relative to some oracle the problem is not in SZK. -/
def OracleSeparation : Prop :=
  ∀ (α β : ℕ → ℝ) (gap : ∀ n, β n < α n), (∀ n, 0 ≤ β n ∧ α n ≤ 1) → NoticeableGap α β →
    ¬ (Logarithmic fun n => R (α n) (β n)) → ∃ O, ¬ InSZKWith O (statisticalDifferenceRelativeTo O α β gap)

/-- For efficiently computable thresholds, the problem is in SZK relative to every oracle exactly if `R = O(log n)`. -/
def OracleDichotomy : Prop :=
  ∀ t : ℕ → Thresholds, PolyTime t →
    let α (n : ℕ) : ℝ := (t n).α
    let β (n : ℕ) : ℝ := (t n).β
    NoticeableGap α β →
      ((∀ O, InSZKWith O (statisticalDifferenceRelativeTo O α β fun n => Rat.cast_lt.2 (t n).gap)) ↔
        Logarithmic fun n => R (α n) (β n))

/-- For thresholds bounded away from 0 and 1, the separation holds for every gap that is not `Ω(1 / log n)`, however small. -/
def OracleSmallGap : Prop :=
  ∀ (α β : ℕ → ℝ) (gap : ∀ n, β n < α n) (δ : ℝ), 0 < δ → (∀ n, δ ≤ β n ∧ α n ≤ 1 - δ) →
    ¬ (Logarithmic fun n => 1 / (α n - β n)) → ∃ O, ¬ InSZKWith O (statisticalDifferenceRelativeTo O α β gap)

/-- With thresholds `1/2 ± ε(n)`, the problem is in SZK relative to every oracle exactly if `ε(n) = Ω(1 / log n)`. -/
def OracleNearOneHalf : Prop :=
  ∀ (ε : ℕ → ℝ) (gap : ∀ n, 1 / 2 - ε n < 1 / 2 + ε n),
    (∀ O, InSZKWith O (statisticalDifferenceRelativeTo O (1 / 2 + ε ·) (1 / 2 - ε ·) gap)) ↔ Logarithmic fun n => 1 / ε n

end StatisticalDifference
