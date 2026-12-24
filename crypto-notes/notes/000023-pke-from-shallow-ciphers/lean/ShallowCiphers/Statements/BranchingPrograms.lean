import ShallowCiphers.Definitions.BranchingPrograms

/-! # The three steps from short witnesses to circular security

Together they give `CircularSecurityFromHardness`. Leaving out the first gives the more general theorem at the end. -/

namespace ShallowCiphers.Statements

/-- A shallow verifier is a branching program of polynomial size (by Lemma 9.6). -/
def ShallowVerifiersArePrograms : Prop := ∀ σ : ℝ, ShortWitnessesAreHard σ → ProgramWitnessesAreHard σ

/-- **Lemma 9.21(a).** If it is hard to decide whether a witness exists, then it is almost as hard to count the
witnesses of a related verifier modulo 2. -/
def SumsFromWitnesses : Prop := ∀ σ σ' : ℝ, 0 < σ' → σ' < σ → ProgramWitnessesAreHard σ → SumsAreHard σ'

/-- Hardness of sums at the exponent σ gives hardness of the hint problem at every γ < 2σ. This is Corollary 9.20 in the
case of pseudorandom formulas, with the plain hint problem of Definition 3.1 as its conclusion. -/
def HintsFromSums : Prop := PseudorandomFormulasExist →
  ∀ σ : ℝ, 1 / 2 < σ → SumsAreHard σ → ∀ γ < 2 * σ, HintProblemIsHard γ

/-- **Theorem 9.4(b)**, for short witnesses. -/
def SchemeFromProgramWitnesses : Prop := ¬NaturalPropertiesExist →
  ∀ σ : ℝ, 1 / 2 < σ → ProgramWitnessesAreHard σ → ∀ β < 2 * σ, PKE β

end ShallowCiphers.Statements
