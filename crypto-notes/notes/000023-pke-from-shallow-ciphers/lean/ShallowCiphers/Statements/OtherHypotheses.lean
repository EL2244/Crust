import ShallowCiphers.Definitions.BranchingPrograms
import ShallowCiphers.Definitions.OtherHypotheses
import ShallowCiphers.Definitions.UniversalHints

/-! # The theorem on the scheme in full generality

Theorem 4.2 with every hypothesis that the paper allows in place of the hint problem. Where the paper assumes the universal
hint problem to be hard at all large lengths, these statements ask it only of powers of two. -/

namespace ShallowCiphers.Statements
open Complexity Cryptography Filter

/-- **Theorem 9.4(a).** If no natural proof works against NC¹, then each of three forms of circular security gives
encryption. -/
def EncryptionFromCircularSecurity : Prop := ¬NaturalPropertiesExist → ∀ γ : ℝ, 1 < γ →
  UniversalHintProblemIsHard γ ∨ HintingGeneratorExists γ ∨ ProjectionKDMExists γ → ∀ β < γ, PKE β

/-- **Theorem 9.4(b).** So does worst-case hardness beyond the square root, for each of three problems. -/
def EncryptionFromWorstCaseHardness : Prop := ¬NaturalPropertiesExist → ∀ σ : ℝ, 1 / 2 < σ →
  ThreeSatIsHard σ ∨ ParitySatIsHard σ ∨ ProgramWitnessesAreHard σ → ∀ β < 2 * σ, PKE β

/-- **Theorem 9.22.** A pseudorandom function in NC¹ gives encryption by itself if its exponent is above 1/2. At any positive
exponent it does so if the hint problem is hard, or if ⊕SAT is hard at an exponent above 1/2. -/
def EncryptionFromFunctionsInNC1 : Prop := ∀ (F : (n : ℕ) → Str n × Str n → F2) (c : ℕ) (s : ℝ), 0 < s →
  (∀ᶠ n in atTop, HasDepth (F n) (c * n.log2) ∧
    Pseudorandom (law fun k x => F n (k, x)) (expSize s n) (1 / expSize s n)) →
  (1 / 2 < s → ∀ β < 2 * s, PKE β) ∧
  (∀ γ : ℝ, 1 < γ → UniversalHintProblemIsHard γ → ∀ β < γ, PKE β) ∧
  (∀ σ : ℝ, 1 / 2 < σ → ParitySatIsHard σ → ∀ β < 2 * σ, PKE β)

end ShallowCiphers.Statements
