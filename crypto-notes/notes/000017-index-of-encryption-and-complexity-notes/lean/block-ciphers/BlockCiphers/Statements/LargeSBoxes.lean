import BlockCiphers.Definitions.LargeSBoxes

namespace BlockCiphers.Statements

/-! ## Large secret S-boxes: CBC-MAC -/

/-- CBC-MAC. Let ε = 1/(2d), let r be large enough, and let ρ ≥ r^(1/2 + ε) be an integer.

(a) If key recovery is hard for every size N^c, then some polynomial-time public-key encryption scheme is secure against
chosen-ciphertext attacks of every polynomial size.

(b) If it is hard for size 2^(N^(1/s)) with some s, then there are indistinguishability obfuscators, one with a public
random string and one without, and such a scheme. They run in time polynomial in t and are secure against size 2^t. -/
def CbcMacGivesEncryption : Prop := ∀ d, 0 < d → ∃ r₀, ∀ r ≥ r₀, ∀ ρ, r ^ (d + 1) ≤ ρ ^ (2 * d) →
  ((∀ c, LargeSBoxes.KeyRecoveryIsHard r ρ (ThreeXors.polynomialSize c)) → ThreeXors.EncryptionExists fun c t => t ^ c) ∧
  ∀ s, 0 < s → LargeSBoxes.KeyRecoveryIsHard r ρ (ThreeXors.subexponentialSize s) →
    ThreeXors.ObfuscatorWithSetupExists ∧ ThreeXors.ObfuscatorExists ∧ ThreeXors.EncryptionExists fun _ t => 2 ^ t

end BlockCiphers.Statements
