import MaxCutOneWay.Definitions.Function
import MaxCutOneWay.Definitions.Hardness
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# What is proved

Numbers refer to the paper. The exponent `γ` is the assumed hardness of the worst case. Each claim is made for circuits
and for programs, with the same model in the assumption and in the conclusion. The numerical claims use the published
bound `ω ≤ 2.372` of Alman, Duan, Vassilevska Williams, Xu, Xu and Zhou, which appears as a hypothesis wherever it is
used.

With weights of `N ^ c₀` bits, `maxCut c₀` asks for the largest weight of a cut, and `findMaxCut c₀` for a cut that has
it. The problem `zeroWeightClique k c₀` has weights up to `n ^ c₀`. For programs, the argument `(2 ^ ·)` or `id` only
sets the length of a word, to `O(N)` or `O(log n)` bits.

From the shared library come the textbook notions. `Str n` is the set of strings of `n` bits. `Efficient` means
computable by a Turing machine in polynomial time. `UniformlyOneWay` is against probabilistic polynomial time, and
`OneWay` is against circuits: those of polynomial size if it holds `Polynomially`, and of size `2 ^ n ^ δ` if it holds
`Subexponentially`. `OneWayFunctionExists` says that some efficient function is `OneWay`.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

/-! ## The front page -/

/-- `F` is one-way against probabilistic polynomial time, and even against programs of time `2 ^ n ^ δ`. (The first
`2 ^ n ^ δ` gives them words of `O(n ^ δ)` bits, and the second bounds their time and their success.) -/
def SubexponentiallyOneWayForPrograms (F : ∀ n, Str n → Str n) : Prop :=
  UniformlyOneWay F ∧ ∃ δ > (0 : ℝ), OneWayForPrograms (fun n => 2 ^ ⌊power δ n⌋₊) F fun n => 2 ^ ⌊power δ n⌋₊

/-- If Max-Cut with `N`-bit weights needs time `2 ^ (γ N)` for all large `N`, then subexponentially secure one-way
functions exist. The task may be to compute the largest weight, or to find a best cut. -/
def OneWayFunctionsExistIfMaxCutNeeds (γ : ℝ) : Prop :=
  ∀ P ∈ [maxCut 1, findMaxCut 1],
    (HardForCircuits P (exponential γ) → OneWayFunctionExists Subexponentially) ∧
    (HardForPrograms (2 ^ ·) P (exponential γ) → ∃ F, Efficient F ∧ SubexponentiallyOneWayForPrograms F)

/-- **If the worst case of Max-Cut needs time `2 ^ (0.906 N)` for all large `N`, then one-way functions exist.** -/
def OneWayFunctionsFromMaxCut : Prop := ω ≤ 2.372 → OneWayFunctionsExistIfMaxCutNeeds 0.906

/-- With Strassen's algorithm alone, and so with no hypothesis on `ω`, Theorem 7.2 gives the exponent 0.969. -/
def OneWayFunctionsFromMaxCutByStrassen : Prop := OneWayFunctionsExistIfMaxCutNeeds 0.969

/-! ## The explicit function `f_N` -/

/-- For large `N` the inputs of `f_N` have at most `N ^ e` bits, and a Turing machine computes the bits of the output
from those of the input in polynomial time. -/
def IsPolynomial (σ : ℚ) (C e : ℕ) : Prop :=
  (∀ᶠ N in atTop, (cutParameters σ C N).inputLength ≤ N ^ e) ∧
    ∃ onBits : ∀ N, BitString (cutParameters σ C N).inputLength → BitString _,
      Efficient onBits ∧ ∀ N z, onBits N (wires z) = wires (cutFunction σ C N z)

/-- If Max-Cut with weights of polynomially many bits needs time `2 ^ (γ N)` for all large `N`, then no algorithm of
time `2 ^ (ε N)` inverts `f_N` with probability `2 ^ (-ε N)`. Again the task may be either of the two. -/
def OneWayIfMaxCutNeeds (γ : ℝ) (σ : ℚ) (C : ℕ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ c₀, ∀ P ∈ [maxCut c₀, findMaxCut c₀],
    (HardForCircuits P (exponential γ) → OneWayForCircuits (cutFunction σ C) (exponential ε)) ∧
    (HardForPrograms (2 ^ ·) P (exponential γ) → OneWayForPrograms (2 ^ ·) (cutFunction σ C) (exponential ε))

/-- **Theorem 1.1,** with the `C = 3400` of Section 5. This `σ` solves the two inequalities that open the proof of
Theorem 7.2, and 651 is `2 σ C + 5` rounded up. -/
def Headline : Prop := ω ≤ 2.372 → IsPolynomial 0.0948826 3400 651 ∧ OneWayIfMaxCutNeeds 0.906 0.0948826 3400

/-- **Section 5.** With the exponent 0.95, the constant `C = 57` and inputs of `N ^ 17` bits are enough. -/
def ShorterInputs : Prop := ω ≤ 2.372 → IsPolynomial 0.1027 57 17 ∧ OneWayIfMaxCutNeeds 0.95 0.1027 57

/-- **Theorem 7.2,** which treats each length separately. One function serves for all four problems and all lengths of
the weights. -/
def OneWayFromCuts : Prop :=
  ∀ γ c : ℝ, 6 / (9 - ω) < γ → γ < 1 → 0 < c → c < ((9 - ω) * γ - 6) / (6 - ω) →
    ∃ (σ : ℚ) (C e : ℕ), IsPolynomial σ C e ∧ ∀ P ∈ cutProblems,
      (∀ᶠ N in atTop, ¬ (P N).SolvedWithoutCoins (exponential γ N) →
        ∀ S ≥ (1 : ℝ), ∀ A, InSize A S → inversion (cutFunction σ C N) A < S * exponential (-c) N) ∧
      ∀ c' : ℝ, 0 < c' → c' < c →
        InvertersGiveSolvers (2 ^ ·) (cutFunction σ C) (exponential (c - c')) (exponential (-c')) P (exponential γ)

/-- **Section 5.** Where the threshold lies. The first two bounds come from `2 ≤ ω ≤ log₂ 7`, which is proved. Every
exponent above the threshold leaves room for some `c` in Theorem 7.2. -/
def Threshold : Prop :=
  6 / 7 ≤ 6 / (9 - ω) ∧ 6 / (9 - ω) < 0.969 ∧ (ω ≤ 2.372 → 6 / (9 - ω) < 0.906) ∧
    ∀ γ > 6 / (9 - ω), 0 < ((9 - ω) * γ - 6) / (6 - ω)

/-- **The end of Section 7.** Padding gives a function on all lengths `n` that is one-way against the cost
`2 ^ n ^ δ`. -/
def UsualForm : Prop :=
  ∀ γ : ℝ, 6 / (9 - ω) < γ → γ < 1 → ∃ F : ∀ n, Str n → Str n, Efficient F ∧ ∀ P ∈ cutProblems,
    (HardForCircuits P (exponential γ) → Subexponentially fun n => OneWay (F n)) ∧
    (HardForPrograms (2 ^ ·) P (exponential γ) → SubexponentiallyOneWayForPrograms F)

/-! ## A one-way function from cliques -/

/-- The two parts of Theorem 10.1. For circuits it is enough to assume hardness for deterministic ones. -/
def InvertingFindsCliques (γ : ℝ) (F : ∀ n, Str n → Str n) : Prop :=
  ∀ c : ℝ, ∀ᶠ k : ℕ in atTop, ∀ c₀,
    (∀ᶠ n in atTop, ¬ (zeroWeightClique k c₀ n).SolvedWithoutCoins (power (γ * k) n) →
      ∀ A, InSize A (power c n) → inversion (F n) A < power (-c) n) ∧
    InvertersGiveSolvers id F (power c) (power (-c)) (zeroWeightClique k c₀) (power (γ * k))

/-- **Theorem 10.1.** -/
def OneWayFromCliques : Prop :=
  ∀ γ : ℝ, 6 / (9 - ω) < γ → γ < 1 → ∃ F : ∀ n, Str n → Str n, Efficient F ∧ InvertingFindsCliques γ F

/-- **After Theorem 10.1.** If cliques are hard for infinitely many `k`, then the same function is one-way in the
standard sense. -/
def StandardFormFromCliques : Prop :=
  ∀ γ : ℝ, 6 / (9 - ω) < γ → γ < 1 → ∃ F : ∀ n, Str n → Str n, Efficient F ∧ InvertingFindsCliques γ F ∧
    ((∃ᶠ k : ℕ in atTop, ∃ c₀, HardForCircuits (zeroWeightClique k c₀) (power (γ * k))) →
      Polynomially fun n => OneWay (F n)) ∧
    ((∃ᶠ k : ℕ in atTop, ∃ c₀, HardForPrograms id (zeroWeightClique k c₀) (power (γ * k))) → UniformlyOneWay F)

/-- Every randomized program of time `T` solves the problem at only finitely many powers of two. -/
def HardAtPowersOfTwo (P : ℕ → Problem) (T : ℕ → ℝ) : Prop :=
  ∀ A : ∀ n, (P n).Input → Law (P n).Output, InTime id A T → ∀ᶠ ν in atTop, ¬ (P (2 ^ ν)).SolvedBy (A (2 ^ ν))

/-- **Sections 1 and 10.** The assumption on cliques, with weights up to `n ^ (k + 1)`, follows from the one on cuts,
with an arbitrarily small loss in the exponent. For circuits this holds for every `k`. For programs it holds for all
large `k`, and for every `k` at the powers of two. (The bound `2 / 3` leaves time to write down the `n ^ 2` edges when
`k = 3`.) -/
def CliquesAreAsHardAsCuts : Prop :=
  ∀ γ' γ : ℝ, 2 / 3 < γ' → γ' < γ → ∀ P ∈ cutProblems ∪ Set.range findMaxCut,
    (HardForCircuits P (exponential γ) →
      ∀ k ≥ 3, HardForRandomCircuits (zeroWeightClique k (k + 1)) (power (γ' * k))) ∧
    (HardForPrograms (2 ^ ·) P (exponential γ) →
      (∀ᶠ k : ℕ in atTop, HardForPrograms id (zeroWeightClique k (k + 1)) (power (γ' * k))) ∧
      ∀ k ≥ 3, HardAtPowersOfTwo (zeroWeightClique k (k + 1)) (power (γ' * k)))

/-! ## Proofs that there is no solution -/

/-- A deterministic verifier of time `2 ^ (γ N)` can be convinced that all cuts weigh less than `t`, exactly when this
is true. A proof has `2 ^ (ρ N)` bits, and `ρ` is rational so that this length carries no advice. -/
def NoLargeCutProvableIn (γ : ℝ) : Prop :=
  ∃ ρ : ℚ, ρ < γ ∧ ∀ c₀, ∃ verifier :
      ∀ N, ((Fin N → Fin N → Long c₀ N) × Bounded (N * N * 2 ^ N ^ c₀)) × BitString (2 ^ ⌊ρ * N⌋₊) → Bool,
    Explicit (2 ^ ·) (fun N input => .pure (verifier N input)) (exponential γ) ∧
    ∀ᶠ N in atTop, ∀ w t, (∃ proof, verifier N ((w, t), proof) = true) ↔ ∀ x, cutWeight c₀ N w x < t.val

/-- **Sections 1 and 2.** In exponential time, the conclusion of the barrier is true. -/
def NoLargeCutIsProvable : Prop :=
  (∀ γ > (3 + ω) / 6, NoLargeCutProvableIn γ) ∧ (ω ≤ 2.372 → NoLargeCutProvableIn 0.896)

/-! ## Attacks (Section 6)

These also show that the circuits and programs of the statements can do what one expects of them. -/

/-- Trying every secret clique inverts `f_N` in time about `2 ^ (σ N)`. -/
def ExhaustiveSearchInverts : Prop :=
  ∀ (σ : ℚ) (C : ℕ) (ε : ℝ), 0 < σ → σ < 1 → 0 < C → σ < ε →
    ∃ A, Explicit (2 ^ ·) A (exponential ε) ∧ ∀ N, inversion (cutFunction σ C N) (A N) = 1

/-- For all large `N`, a deterministic circuit and a randomized program solve the problem in time `2 ^ (γ N)`. This
contradicts both `HardForCircuits` and `HardForPrograms`. -/
def SolvedIn (γ : ℝ) (P : ℕ → Problem) : Prop :=
  (∀ᶠ N in atTop, (P N).SolvedWithoutCoins (exponential γ N)) ∧
    ∃ A : ∀ N, (P N).Input → Law (P N).Output, InTime (2 ^ ·) A (exponential γ) ∧ ∀ᶠ N in atTop, (P N).SolvedBy (A N)

/-- Trying every cut takes time about `2 ^ N`. -/
def ExhaustiveSearchSolves : Prop := ∀ P ∈ cutProblems ∪ Set.range findMaxCut, ∀ γ > (1 : ℝ), SolvedIn γ P

/-- Max-Cut on the graphs whose weights have only `ρ N` bits. -/
def shortMaxCut (ρ : ℝ) (N : ℕ) : Problem :=
  { maxCut 1 N with valid := fun w : Fin N → Fin N → Long 1 N => ∀ u v, |((w u v).val : ℝ)| ≤ exponential ρ N }

/-- Long weights are essential: Williams's algorithm takes time about `2 ^ (ρ N) · 2 ^ (ω N / 3)`, which refutes the
assumption for weights of `0.11 N` bits. -/
def ShortWeightsAreEasy : Prop :=
  (∀ ρ γ : ℝ, 0 ≤ ρ → ρ + ω / 3 < γ → SolvedIn γ (shortMaxCut ρ)) ∧ (ω ≤ 2.372 → SolvedIn 0.906 (shortMaxCut 0.11))

end MaxCutOneWay
