import BlockCiphers.Definitions.SchemeSecurity

namespace BlockCiphers.Statements

/-! ## The hint problem from short witnesses -/

section
open ThreeXors

/-- Part (b) of the general theorem on the scheme. Suppose that natural properties against NC¹ do not exist, and let
σ = g/h > 1/2. If 3-SAT, short witnesses or ⊕SAT are hard at the exponent σ, then PKE(β) holds for all β = a/b < 2σ. The
verifier of the witnesses has logarithmic depth, where the paper allows a branching program of polynomial size. -/
def EncryptionFromWorstCaseHardness : Prop :=
  ¬NaturalProperties.ExistAgainstNC1 → ∀ g h a b, 0 < h → 0 < b → h < 2 * g → a * h < 2 * g * b →
    ThreeSatHard g h ∨ ShortWitnessesAreHard g h ∨ ParitySatHard g h → Encryption a b

end

end BlockCiphers.Statements
