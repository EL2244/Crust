import BlockCiphers.Definitions.Encryption
import BlockCiphers.Definitions.SchemeSecurity

namespace BlockCiphers.Statements

/-! ## What the scheme needs

The paper's first requirement is that pseudorandom formulas exist. It is stated here as the absence of natural properties
against NC¹, which the paper proves to be equivalent. That equivalence is not formalized. -/

/-- The scheme, part (a). If the hint problem is hard for size 2^((log L)^γ), where γ = g/h > 1, then PKE(β) holds for
all β = a/b < γ. -/
def SchemeFromHintProblem : Prop := ¬NaturalProperties.ExistAgainstNC1 → ∀ g h a b, 0 < h → 0 < b → h < g → a * h < g * b →
  ThreeXors.HintsHard g h → ThreeXors.Encryption a b

/-- The scheme, part (b). The same from secret-key encryption that is secure for one key-dependent message, each of whose
bits depends on one bit of the key. -/
def SchemeFromKeyDependentMessages : Prop := ¬NaturalProperties.ExistAgainstNC1 → ∀ g h a b, 0 < h → 0 < b → h < g → a * h < g * b →
  ThreeXors.ProjectionKDM g h → ThreeXors.Encryption a b

/-- The scheme, part (c). If short witnesses are hard at an exponent σ = g/h > 1/2, then PKE(β) holds for all
β = a/b < 2σ. -/
def SchemeFromShortWitnesses : Prop := ¬NaturalProperties.ExistAgainstNC1 → ∀ g h a b, 0 < h → 0 < b → h < 2 * g → a * h < 2 * g * b →
  ThreeXors.ShortWitnessesAreHard g h → ThreeXors.Encryption a b

/-- Every shallow function is a short sum of products. For every d there are p and α = c/(c + 1) such that, for large μ,
every function of μ bits and depth d log μ + d is a (T, Λ)-sum of products with T = (log μ)^p and Λ ≤ μ^α. The paper
uses a larger T, which only adds factors that may be taken to be 1. -/
def SumsOfProducts : Prop := ∀ d, ∃ p c N, ∀ μ ≥ N, ∃ Λ, Λ ^ (c + 1) ≤ μ ^ c ∧
  ∀ f : ThreeXors.Table μ, ThreeXors.IsFormula (d * μ.log2 + d) f → ThreeXors.IsShortSumOfProducts (μ.log2 ^ p) Λ f

end BlockCiphers.Statements
