import Bisection.Statements
import FiveNGates.Definitions
import Shared.Complexity.Definitions.CircuitClasses

/-! # The results of the paper -/

noncomputable section

namespace FiveNGates

open Filter
open Complexity (Lang P SIZE io atLength)

/-- **Theorem 1.1.** A circuit with `5.23 n` gates predicts a sumset extractor barely better than a coin toss. -/
def ExtractorsNeedManyGates : Prop :=
  ∀ n : ℕ, 2 ^ 524900 ≤ n → ∀ (g : BitString n → F2) (δ : ℝ), IsSumsetExtractor g (n / 10 ^ 9) δ →
    ∀ f : BitString n → F2, HasCirc f ⌊5.23 * (n : ℝ)⌋₊ → agreement f g ≤ 1 / 2 + δ + 2 ^ (-√n)

/-! ## Sumset decompositions (Section 5) -/

/-- **Theorem 5.2.** Every function with a circuit of `5.23 n` gates has a sumset decomposition. -/
def SmallCircuitsDecompose : Prop :=
  ∀ n : ℕ, 2 ^ 524900 ≤ n →
    ∀ f : BitString n → F2, HasCirc f ⌊5.23 * (n : ℝ)⌋₊ → HasSumsetDecomposition f (1 / 10 ^ 9)

/-- A function with a sumset decomposition of any rate `ε` cannot predict an extractor for entropy `ε n`. -/
def DecompositionsDoNotPredict : Prop :=
  ∀ n > 0, ∀ (f g : BitString n → F2) (ε δ : ℝ), HasSumsetDecomposition f ε → IsSumsetExtractor g (ε * n) δ →
    agreement f g ≤ 1 / 2 + δ + 2 ^ (-√n)

/-! ## The plain cut (Sections 2 and 8) -/

/-- For all large `n`, circuits of `c n` gates have sumset decompositions of some fixed positive rate, and these consist
of rectangles. -/
def Reaches (c : ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ f : BitString n → F2, HasCirc f ⌊c * n⌋₊ → HasRectangleDecomposition f ε

/-- **Theorem 8.1.** The narrower the cut that a local rule makes in the cubic tree, the better the bound. Local rules
are those of note 000216 on cubic graphs. -/
def PlainCut : Prop :=
  ∀ (r : ℕ) (rule : Bisection.Rule) (ν θ c : ℝ), Bisection.IsLocalRule r rule → Bisection.cutProbability rule ≤ ν →
    Bisection.bias rule ≤ θ → 0 < ν → ν ≤ 1 → 1 < c → c < 1 + (1 - 2 * θ) / (3 * ν) → Reaches c

/-- The plain cut with the majority rule, which is analyzed by hand. -/
def ByHand : Prop := Reaches 4.56

/-- The plain cut with the rule that is analyzed by computer. -/
def ByComputer : Prop := Reaches 5.16

/-! ## A hard function in P -/

/-- A language at the length `n`, as a function on bit strings. -/
def slice (L : Lang) (n : ℕ) (x : BitString n) : F2 := if atLength L n (fun i => x i = 1) then 1 else 0

/-- The language is a sumset extractor for polylogarithmic entropy, with polynomially small error. -/
def IsExtractorLanguage (L : Lang) : Prop :=
  ∃ C : ℕ, ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, IsSumsetExtractor (slice L n) (Real.logb 2 n ^ C) (n ^ (-γ))

/-- The language needs more than `c n` gates at every large length, and circuits of that size predict it with only a
polynomially small advantage. The gates of `SIZE` are the same as those of `HasCirc`. -/
def IsHard (L : Lang) (c : ℝ) : Prop :=
  L ∉ io (SIZE fun n => ⌊c * n⌋₊) ∧ ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ f : BitString n → F2, HasCirc f ⌊c * n⌋₊ → agreement f (slice L n) ≤ 1 / 2 + n ^ (-γ)

/-- Every such extractor needs more than `5.23 n` gates. -/
def ExtractorLanguagesAreHard : Prop := ∀ L, IsExtractorLanguage L → IsHard L 5.23

/-- The theorem of Chattopadhyay and Liao (STOC 2022), for one output bit. It is not proved here. -/
def ChattopadhyayLiao : Prop := ∃ L ∈ P, IsExtractorLanguage L

/-- Given their extractor, a language in P needs more than `5.23 n` gates, even on average. -/
def HardLanguageInP : Prop := ChattopadhyayLiao → ∃ L ∈ P, IsHard L 5.23

/-! ## What rests on the computer -/

/-- The bounds `5.16 n` and `5.23 n` follow from Propositions 7.4 and 9.5, the computer's analysis of the best rule. The
paper quotes these from the note on cubic graphs, where `StarsAndPairs` states the two together. -/
def FromTheBestRule : Prop :=
  Bisection.StarsAndPairs →
    ExtractorsNeedManyGates ∧ SmallCircuitsDecompose ∧ ByComputer ∧ ExtractorLanguagesAreHard ∧ HardLanguageInP

/-! ## The theorems are not empty -/

/-- If we do not ask for polynomial time, there are sumset extractors with error `1 / n` for logarithmic entropy, and
so for the entropy of Theorem 1.1. -/
def ExtractorsExist : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ g : BitString n → F2, IsSumsetExtractor g (30 * Real.logb 2 n) (1 / n) ∧
    (2 ^ 524900 ≤ n → IsSumsetExtractor g (n / 10 ^ 9) (1 / n))

end FiveNGates
