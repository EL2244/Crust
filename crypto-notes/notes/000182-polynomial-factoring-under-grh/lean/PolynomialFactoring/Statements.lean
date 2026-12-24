import PolynomialFactoring.Definitions
import PolynomialFactoring.Schemes.Definitions

/-! # The theorems -/

noncomputable section

namespace PolynomialFactoring

/-- **Theorem 1.1.** Under the generalized Riemann hypothesis, a polynomial of degree `n` over the field with `q`
elements can be factored deterministically in time `n ^ O(log log n) · (log q) ^ O(1)`. -/
def Factoring : Prop := GRH → FactorsInTime fun n => (n : ℝ) ^ loglog n

/-- **Section 9.** A half-plane free of zeros is enough. -/
def FactoringFromHalfPlane : Prop := ZeroFreeHalfPlane → FactorsInTime fun n => (n : ℝ) ^ loglog n

/-- **Theorem 8.4, the combinatorial theorem.** A closed configuration of width `C log log n` has told all its points
apart. -/
def NeverStuck : Prop := ∃ η > 0, ∃ C : ℝ, ∀ n w : ℕ, 3 ≤ n → C * loglog n ≤ w → WidthSuffices η w n

/-- **Section 7.** If the combinatorial theorem holds at some constant width, then under GRH polynomials can be factored
in polynomial time. -/
def PolynomialTimeAtConstantWidth : Prop :=
  GRH → (∃ η > 0, ∃ w, ∀ n, WidthSuffices η w n) → FactorsInTime fun n => n

/-- **Section 7.** Polynomial time would also follow from the schemes conjecture. This implication is due to Ivanyos,
Karpinski and Saxena, and for the wider notion of a matching to their paper with Arora. -/
def PolynomialTimeUnderSchemesConjecture : Prop := GRH → SchemesConjecture → FactorsInTime fun n => n

end PolynomialFactoring
