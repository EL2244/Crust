import BlockCiphers.Definitions.SecretSBoxes

namespace BlockCiphers.Statements

/-! ## Three layers of secret S-boxes, Feistel networks and truncated PMAC -/

section
open SecretSBoxes

/-- Let ε = 1/d, let the number K of words be large enough, and let ρ ≥ K^ε be an integer. Each of six assumptions on
N^ρ known plaintexts gives public-key encryption, and in its subexponential form it also gives obfuscation. -/
def SecretSBoxesGiveEncryption : Prop := ∀ d, 0 < d → ∃ K₀, ∀ K ≥ K₀, ∀ ρ, K ≤ ρ ^ d →
  (GivesEncryption (KeyRecoveryIsHard (AesLikeDesign K) ρ) ∧
    GivesEncryption (KeyRecoveryIsHard (FourBranchDesign K) ρ) ∧
    GivesEncryption (KeyRecoveryIsHard (FeistelDesign K) ρ)) ∧
  GivesEncryption (CodebookRecoveryIsHard (IsAesLike K) ρ) ∧
  GivesEncryption (CodebookRecoveryIsHard (IsFeistel K) ρ) ∧
  GivesEncryption (CodebookRecoveryIsHard (IsPmac K) ρ)

end

end BlockCiphers.Statements
