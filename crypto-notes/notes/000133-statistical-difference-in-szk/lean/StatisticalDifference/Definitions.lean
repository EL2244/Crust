import Shared.Cryptography.Definitions.Queries
import Shared.Cryptography.Definitions.StatisticalDifference
import Shared.Cryptography.Definitions.ZeroKnowledge

/-!
# Definitions

Distributions (`Law`), entropy, Turing machines, circuits, interactive proofs, the class SZK and the problems Statistical
Difference and Entropy Difference are those of the shared library. `F2` is the type of bits, and `Str m` that of strings of `m`
bits. This file adds what is particular to the paper. The thresholds are always `α` (far) and `β` (near).
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Filter

/-! ## The information in a sample (Section 2) -/

/-- A fair bit selects one of two distributions. The outcome is a noisy copy of the bit, whose correlation with it is `ρ`,
together with a sample of the selected distribution. The paper writes `λ` for `ρ`, and `Z_λ` for this experiment. -/
def noisySample {Y : Type} (P : F2 → Law Y) (ρ : ℝ) : Law (F2 × Y) := do
  let b ← unif F2
  let sample ← P b
  let flip ← bernoulliBit ((1 - ρ) / 2)
  return (b + flip, sample)

/-- `I_λ`: the mutual information between the noisy copy of the bit and the sample. -/
def information {Y : Type} (P : F2 → Law Y) (ρ : ℝ) : ℝ := (noisySample P ρ).mutualInfo Prod.fst Prod.snd

/-! ## Oblivious transformations (Section 2.5) -/

/-- An oblivious transformation tosses fair coins to choose `t` bits and an auxiliary string, without regard to the two
distributions. -/
structure Oblivious (t : ℕ) where
  (coins length : ℕ)
  choose : Str coins → (Fin t → F2) × Str length

/-- It outputs the string, together with an independent sample of the distribution that each bit selects. -/
def Oblivious.output {t : ℕ} {Y : Type} (X : Oblivious t) (P : F2 → Law Y) : Law (Str X.length × (Fin t → Y)) := do
  let (b, string) ← law X.choose
  let samples ← Law.pi fun i => P (b i)
  return (string, samples)

/-- Two oblivious transformations, with `t` samples each, turn the distance into a difference of entropies. -/
def HasObliviousReduction (α β : ℝ) (t : ℕ) : Prop :=
  ∃ X Y : Oblivious t, ∀ (S : Type) (P : F2 → Law S),
    (α ≤ statDist (P 0) (P 1) → 1 ≤ (X.output P).entropy - (Y.output P).entropy) ∧
    (statDist (P 0) (P 1) ≤ β → (X.output P).entropy - (Y.output P).entropy ≤ -1)

/-! ## Provers that send a few bits (Section 4) -/

/-- The problem has an interactive proof, with completeness `α` and soundness error `β`, in which the verifier asks one question
and the prover answers with at most `k` bits. The proof need not be zero knowledge. -/
def HasLaconicProof {ι : Type} [Coded ι] (A : PromiseProblem ι) (k : ℕ) (α β : ℝ) : Prop :=
  ∃ V : ι → Verifier, Verifier.IsEfficient V ∧ (∀ x, (V x).rounds = 1 ∧ (V x).answerLength ≤ k) ∧
    (∀ x ∈ A.yes, ∃ P, α ≤ (V x).acceptance P) ∧ ∀ x ∈ A.no, ∀ P, (V x).acceptance P ≤ β

/-! ## Thresholds that approach each other (Section 5) -/

/-- The exponent of the cost, (5.1). It is at most `1 / (α - β)`, and of that order away from 0 and 1. -/
def R (α β : ℝ) : ℝ := β * (1 - α) / (α * (α - β))

/-- Rational thresholds, as the input or output of an algorithm. They are written in binary. -/
structure Thresholds where
  (α β : ℚ)
  nonneg : 0 ≤ β
  gap : β < α
  le_one : α ≤ 1

instance : Coded Thresholds :=
  .comap (fun t : Thresholds => (Binary.mk t.α, Binary.mk t.β)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by cases h; rfl

/-- A polynomial in this number is `2 ^ O(R) · poly(1 / (α - β))`. -/
def Thresholds.cost (t : Thresholds) : ℕ := ⌈(2 : ℝ) ^ R t.α t.β / (t.α - t.β)⌉₊

/-- Statistical Difference with the thresholds `α n` and `β n` on instances of length `n`. As in the paper, an instance can be
padded to any greater length: `(C, k)` is the pair `C` followed by `k` symbols of padding, and its length is counted in symbols.
(A symbol of padding takes two bits. Counted in bits, every code has odd length.) -/
def statisticalDifferenceByLength (α β : ℕ → ℝ) (gap : ∀ n, β n < α n) : PromiseProblem (CircuitPair × ℕ) where
  yes := {x | α (codeLength x.1 + x.2) ≤ x.1.distance}
  no := {x | x.1.distance ≤ β (codeLength x.1 + x.2)}
  disjoint _ yes no := absurd (le_trans yes no) (not_le.2 (gap _))

/-- `α(n) - β(n) ≥ 1 / poly(n)`. -/
def NoticeableGap (α β : ℕ → ℝ) : Prop := ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c ≤ α n - β n

/-- `f(n) = O(log n)`. -/
def Logarithmic (f : ℕ → ℝ) : Prop := f =O[atTop] fun n => Real.log n

/-! ## Black boxes (Definition 7.1) -/

/-- Two functions `C₀` and `C₁` from `m` bits to `m` bits, as one oracle that answers the query `(b, r)` with `C_b(r)`. -/
abbrev FunctionPair (m : ℕ) : Type := F2 × Str m → Str m

/-- The output distribution of function number `b`. -/
def FunctionPair.output {m : ℕ} (C : FunctionPair m) (b : F2) : Law (Str m) := law fun r => C (b, r)

/-- The statistical distance between the two output distributions. -/
def FunctionPair.distance {m : ℕ} (C : FunctionPair m) : ℝ := statDist (C.output 0) (C.output 1)

/-- A randomized algorithm that makes at most `q` adaptive queries to a pair of functions on `m` bits, and outputs `ℓ` bits. Its
computation is not limited. -/
structure BlackBox (m q ℓ : ℕ) where
  algorithm : Law (QueryAlg (F2 × Str m) (Str m) (Str ℓ))
  few_queries : ∀ A ∈ algorithm.support, ∀ C, (A.asked C).length ≤ q

/-- The output distribution `X^C`. -/
def BlackBox.output {m q ℓ : ℕ} (X : BlackBox m q ℓ) (C : FunctionPair m) : Law (Str ℓ) := X.algorithm.map (·.run C)

/-- There is a black-box reduction to Entropy Difference on `m` bits, with query complexity `q` and output length `ℓ`. -/
def HasBlackBoxReduction (α β : ℝ) (m q ℓ : ℕ) : Prop :=
  ∃ X Y : BlackBox m q ℓ, ∀ C : FunctionPair m,
    (α ≤ C.distance → 1 ≤ (X.output C).entropy - (Y.output C).entropy) ∧
    (C.distance ≤ β → (X.output C).entropy - (Y.output C).entropy ≤ -1)

/-- There is a black-box polarization to the thresholds `1 - ε` and `ε`, with query complexity `q` and output length `ℓ`. -/
def HasBlackBoxPolarization (α β ε : ℝ) (m q ℓ : ℕ) : Prop :=
  ∃ D₀ D₁ : BlackBox m q ℓ, ∀ C : FunctionPair m,
    (α ≤ C.distance → 1 - ε ≤ statDist (D₀.output C) (D₁.output C)) ∧
    (C.distance ≤ β → statDist (D₀.output C) (D₁.output C) ≤ ε)

end StatisticalDifference
