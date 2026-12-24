import ShallowCiphers.Definitions.Generators
import ShallowCiphers.Definitions.UniversalHints

/-! # The reduction from sums to the hint problem -/

namespace ShallowCiphers.Statements
open Complexity Cryptography

/-- **Theorem 9.18.** Given a generator, a solver for 2^u hidden bits adds up a branching program over almost u² bits, in
size polynomial in its own. Here 2^Δ bounds the sizes of the program and of the generator. -/
def SolversComputeSums : Prop := ∃ C, ∀ (u L Δ v l p : ℕ) (M : Str p × Str v → F2),
  1 ≤ u → u ≤ L → 1 ≤ Δ → C * (u + v) * Δ ^ 3 ≤ u ^ 2 →
  Nonempty (Generator l (2 ^ (C * L)) (2 ^ Δ) (2 ^ Δ) (C * L)) → 2 * C * L ≤ l → l ≤ 2 ^ Δ →
  p ≤ 2 ^ Δ → HasProgram M (2 ^ Δ) → ¬HasCirc (fun y => ∑ x, M (y, x)) (2 ^ (C * L)) → HintProblemIsHardAt u L

/-- **Corollary 9.20.** Given generators, hardness of sums at the exponent σ > 1/2 gives HH(γ) for all γ < 2σ. -/
def UniversalHintsFromSums : Prop := GeneratorsExist →
  ∀ σ : ℝ, 1 / 2 < σ → SumsAreHard σ → ∀ γ < 2 * σ, UniversalHintProblemIsHard γ

/-- The last claim of Corollary 9.20. -/
def FormulasGiveGenerators : Prop := PseudorandomFormulasExist → GeneratorsExist

/-- **Theorem 9.16.** Pseudorandom formulas and HH(γ), for γ > 1, give PKE(β) for all β < γ. -/
def SchemeFromUniversalHints : Prop := PseudorandomFormulasExist →
  ∀ γ : ℝ, 1 < γ → UniversalHintProblemIsHard γ → ∀ β < γ, PKE β

end ShallowCiphers.Statements
