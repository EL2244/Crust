import BlockCiphers.Definitions.AnyShallowCipher

namespace BlockCiphers.Statements

/-! ## Any shallow cipher above the square root -/

/-- If some shallow keyed function is hard to learn at an exponent σ = g/h > 1/2, then PKE(β) holds for all
β = a/b < 2σ. The paper's theorem on any shallow cipher follows by a short step that is not formalized. -/
def EncryptionFromHardnessOfLearning : Prop := ∀ g h a b, 0 < h → 0 < b → h < 2 * g → a * h < 2 * g * b →
  AnyShallowCipher.HardToLearn g h → ThreeXors.Encryption a b

end BlockCiphers.Statements
