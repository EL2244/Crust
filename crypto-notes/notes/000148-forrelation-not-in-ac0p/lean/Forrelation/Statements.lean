import Forrelation.Definitions
import Shared.Quantum.Definitions.Efficient
import Shared.Quantum.Definitions.Queries

/-!
# What is proved

The lists have length `N = 2 ^ k`, so `log N` is `k`. `InSizeDepth (.andOrMod p) f s h` says that `f` has an AC⁰[p] circuit with
at most `s` gates and depth at most `h`. Negations count towards neither, which makes the lower bounds a little stronger than
in the paper. `Cube.levelL1 f j` is the sum of the absolute values of the Fourier coefficients of `f` at level `j`.
-/

namespace Forrelation
open Complexity Shared.Quantum Filter

/-! ## Forrelation is easy for a quantum computer -/

/-- One quantum query accepts with probability `(1 + forr) / 2`. -/
def OneQuery : Prop :=
  ∀ k, ∃ A : QueryAlgorithm (Variable k × Bool) Bool, A.queries = 1 ∧
    ∀ z : Input k, A.acceptance (phaseOracle z) = (1 + forr z) / 2

/-- A constant number of quantum queries solves Forrelation. -/
def ConstantQueries : Prop :=
  ∃ q, ∀ k, ∃ A : QueryAlgorithm (Variable k × Bool) Bool, A.queries ≤ q ∧
    (∀ z ∈ (forrelation k).yes, 2 / 3 ≤ A.acceptance (phaseOracle z)) ∧
    (∀ z ∈ (forrelation k).no, A.acceptance (phaseOracle z) ≤ 1 / 3)

/-! ## It is hard for circuits that count modulo a prime -/

/-- **Theorem 1.1.** An AC⁰[p] circuit for Forrelation of depth `h` and size `s` has `log s ≥ (N / log² N) ^ (1 / 6h) / Cₚ`. -/
def CircuitLowerBound : Prop :=
  ∀ p : ℕ, p.Prime → ∃ C : ℝ, 0 < C ∧ ∀ (k h s : ℕ) (f : Input k → Bool), C ≤ 2 ^ k → 1 ≤ h → 4 ≤ s →
    InSizeDepth (.andOrMod p) f s h → (forrelation k).SolvedBy f →
      (2 ^ k / k ^ 2 : ℝ) ^ (1 / (6 * h) : ℝ) / C ≤ Real.logb 2 s

/-- **Forrelation is not in AC⁰[p].** At constant depth, the size is exponential in a power of `N`. -/
def ExponentialSize : Prop :=
  ∀ p h : ℕ, p.Prime → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ∀ (s : ℕ) (f : Input k → Bool),
    InSizeDepth (.andOrMod p) f s h → (forrelation k).SolvedBy f → (2 : ℝ) ^ ((2 ^ k : ℝ) ^ ε) ≤ s

/-- **Theorem 1.2.** Relative to some oracle, a language of BQP lies outside ModₚPH for every prime `p`. -/
def OracleSeparation : Prop :=
  ∃ O : Lang, ∃ L ∈ BQPWith O, ∀ p : ℕ, p.Prime → ¬ ModPH p O L

/-- **The end of Section 6.5.** The separation survives if a randomized machine may query the hierarchy. So it applies to
Toda's class `BPP ^ ⊕P`. -/
def OracleSeparationRandomized : Prop :=
  ∃ O : Lang, ∃ L ∈ BQPWith O, ∀ p : ℕ, p.Prime → ¬ ∃ B, ModPH p O B ∧ L ∈ BPPWith B

/-- It also survives if such machines are stacked, each with the language of the one below as its oracle. This covers, for one
modulus, the hierarchy of Green, Köbler, Regan, Schwentick and Torán, which passes from `A` to `NPᴬ`, `coNPᴬ` and `ModₚPᴬ`. -/
def OracleSeparationStacked : Prop :=
  ∃ O : Lang, ∃ L ∈ BQPWith O, ∀ p : ℕ, p.Prime → ¬ Relation.TransGen (fun A B => ModPH p A B ∨ B ∈ BPPWith A) O L

/-! ## It is hard for polynomials -/

/-- **Theorem 1.3, first part.** Forrelation has probabilistic degree `Ω(N ^ (1/8))`, uniformly over all fields. -/
def DegreeOverEveryField : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ (K : Type) [Field K] (d : ℕ),
    ProbDegreeLE K (forrelation k) d → c * (2 ^ k : ℝ) ^ (1 / 8 : ℝ) ≤ d

/-- **Theorem 1.3, second part.** Modulo a prime it has probabilistic degree `Ω(N ^ (1/6) / (log N) ^ (1/3))`. -/
def DegreeModuloPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ d : ℕ,
    ProbDegreeLE (ZMod p) (forrelation k) d → c * (2 ^ k : ℝ) ^ (1 / 6 : ℝ) / (k : ℝ) ^ (1 / 3 : ℝ) ≤ d

/-- **Theorem 6.6.** Some distribution is strongly forrelated on average, and yet looks uniform (a) to the test
whether a polynomial of low degree vanishes, and (b), with a smaller error, to a Boolean function of low degree. -/
def ForrelatedDistribution : Prop :=
  ∃ C : ℝ, ∀ k, ∃ μ : Law (Input k), 0.62 < μ.ex forr ∧ ∀ (K : Type) [Field K] (d : ℕ), 1 ≤ d →
    (∀ P : Input k → K, HasCubeDegreeLE P d →
      |μ.pr (P · ≠ 0) - (unif (Input k)).pr (P · ≠ 0)| ≤ C * (d ^ 4 / √(2 ^ k) : ℝ) ^ (1 / 5 : ℝ)) ∧
    (∀ f : Input k → Bool, HasCubeDegreeLE (fun z => ((f z).toNat : K)) d →
      |μ.pr (f · = true) - (unif (Input k)).pr (f · = true)| ≤ C * Ξ d / √(2 ^ k))

/-! ## The score

A polynomial `P` *accepts* the input `x` if `P x ≠ 0`. -/

/-- **Lemma 3.2.** The score exceeds the probability of accepting by a surplus, which is small if the degree is low. -/
def SurplusIsSmall : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (P : (Fin n → Bool) → K) (q : ℝ), 0 < q → q < 1 → HasCubeDegreeLE P d →
    score q P - (unif (Fin n → Bool)).pr (P · ≠ 0) ∈ Set.Icc 0 (d * (1 - q))

/-- **Lemma 3.3.** If a bit moves the score, up or down, then fixing it at random lowers the score by at least a
proportionate amount on average. -/
def FixingABitCosts : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (P : (Fin (n + 1) → Bool) → K) (i : Fin (n + 1)) (q : ℝ), 0 < q → q < 1 →
    let s (a : Bool) := score q fun x => P (i.insertNth a x)
    (s false + s true) / 2 + (1 - q) / (1 + q) * (|s false - s true| / 2) ≤ score q P

/-- **The end of Section 3.** Hence the effects of single bits on acceptance have a small total. -/
def LevelOneBound : Prop := open Classical in
  ∀ (K : Type) [Field K] (n d : ℕ) (P : (Fin n → Bool) → K), HasCubeDegreeLE P d →
    Cube.levelL1 (fun x => if P x ≠ 0 then 1 else 0) 1 ≤ 2 * d

/-! ## The level-two sum -/

/-- **Theorem 1.4.** A Boolean function of degree `d` has level-two sum `O(d³ log d)`. The field need not be a prime field. -/
def LevelTwoBound : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (f : (Fin n → Bool) → Bool), 1 ≤ d →
    HasCubeDegreeLE (fun x => ((f x).toNat : K)) d → Cube.levelL1 (fun x => (f x).toNat) 2 ≤ Ξ d

/-- **Theorem 8.2.** The same holds for the normalized rank of a matrix of polynomials that is a projection at every point of
the cube. -/
def LevelTwoBoundForProjections : Prop :=
  ∀ (K : Type) [Field K] (n R d : ℕ) (P : (Fin n → Bool) → Matrix (Fin R) (Fin R) K), 1 ≤ d →
    (∀ a b, HasCubeDegreeLE (fun x => P x a b) d) → (∀ x, P x * P x = P x) →
      Cube.levelL1 (fun x => ((P x).rank / R : ℝ)) 2 ≤ Ξ d

end Forrelation
