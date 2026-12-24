import BlockCiphers.Definitions.SchemeSecurity

namespace BlockCiphers.Statements

/-! ## Encryption from pseudorandom formulas

The general form of the theorem on the scheme. Its part (b) is in `Statements.ShortWitnesses`. -/

section
open ThreeXors

/-- Part (a). Suppose that natural properties against NC¹ do not exist, and let γ = g/h > 1. A hard hint problem, a
hinting generator or a projection-KDM secure scheme at the quasi-polynomial exponent γ gives PKE(β) for all
β = a/b < γ. -/
def EncryptionFromCircularSecurity : Prop :=
  ¬NaturalProperties.ExistAgainstNC1 → ∀ g h a b, 0 < h → 0 < b → h < g → a * h < g * b →
    HintsHard g h ∨ HintingPRG g h ∨ ProjectionKDM g h → Encryption a b

end

end BlockCiphers.Statements
