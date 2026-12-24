import ShallowCiphers.Definitions.Oracle

/-! # The proof has to look at the gates -/

namespace ShallowCiphers.Statements
open Complexity Cryptography Filter

/-- **Theorem 12.1.** Relative to some oracle the main theorem is false, and so is the theorem on low rank. -/
def FailsRelativeToAnOracle : Prop := ∃ O : Oracle,
  -- A cipher with a key of n bits satisfies the hypothesis of Theorem 1.2 at every exponent below 1.
  (∃ E : CipherFamily, (∀ n, E.keyLength n = n) ∧ (∀ n k, Function.Bijective (E.encrypt n k)) ∧
    O.Shallow E ∧ ∀ s < (1 : ℝ), O.HardToPredict E s) ∧
  -- PKE(β) fails for every β > 1. So do a weak form of encryption by circuits, and key agreement with any number of messages.
  (∀ β > (1 : ℝ), ¬O.PKE β) ∧ ¬O.EncryptionExists ∧ O.BreaksAllProtocols ∧
  -- Some shallow functions have high rank.
  ∀ α < (1 : ℝ), ∀ᶠ μ : ℕ in atTop,
    ∃ f : Table μ, O.HasDepth f (2 * μ.log2) ∧ ¬IsSumOfProducts (groups μ) ⌊(μ : ℝ) ^ α⌋₊ f

end ShallowCiphers.Statements
