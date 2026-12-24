import WhiteBox.Protocols.Encryption
import WhiteBox.Protocols.KeyAgreement
import WhiteBox.Protocols.Transfer
import WhiteBox.Statements

/-!
# From a hidden key to a public key (Sections 2 and 5)

1. **Bob withholds one entry,** and Alice finds it with the program (`aliceBit_eq_bobBit`, in `Protocols/Basic`).
2. **Some table must be hard.** An eavesdropper who always finds the withheld bit gives away the whole key, one table after
   another (`recover_fails`, in `Protocols/Recovery`).
3. **The XOR of many withheld bits looks uniform** (`Hard.xor`), and Bob cannot tell whether Alice's addresses come from an
   input (`exists_secureBatch`, in `Protocols/Batch`).
4. One batch is a key agreement. Two batches, of which Alice only pretends to run one, are an oblivious transfer. With a
   compiler, Alice can invent Bob's answers, and then **the program is the ciphertext** (`law_fold`, in
   `Protocols/TwoMessages`).
-/

set_option synthInstance.maxSize 1000

namespace WhiteBox
open Complexity Cryptography Generator

/-- **Theorem 5.1(a).** -/
theorem key_agreement_from_generator : KeyAgreementFromGenerator := by
  intro s p G efficient secure
  obtain ⟨m, batch⟩ := secure.exists_secureBatch efficient
  have hm := batch.size
  have hG := efficient.hostile
  obtain ⟨B⟩ := Spelling.nonempty fun t => Fin (m t) → (G t).BobCoins
  obtain ⟨A⟩ := Spelling.nonempty fun t => Fin (m t) → Block (p t)
  obtain ⟨M⟩ := Spelling.nonempty fun t => Fin (m t) → (G t).Transcript
  refine ⟨_, _, _, keyAgreement B A M, keyAgreement_isKeyAgreement B A M efficient secure.correct batch, fun _ => rfl,
    fun t perfect => ?_⟩
  exact le_antisymm (by simpa [perfect] using error_keyAgreement B A M t) (protocol_error_nonneg _)

/-- **Theorem 5.1(b).** -/
theorem transfer_from_generator : TransferFromGenerator := by
  intro s p G efficient secure
  obtain ⟨m, batch⟩ := secure.exists_secureBatch efficient
  have hm := batch.size
  have hG := efficient.hostile
  obtain ⟨B⟩ := Spelling.nonempty fun t => F2 → Fin (m t) → (G t).BobCoins
  obtain ⟨A⟩ := Spelling.nonempty fun t => (Fin (m t) → Block (p t)) × (Fin (m t) → Addresses (p t))
  obtain ⟨M⟩ := Spelling.nonempty fun t => (G t).Exchange (m t)
  refine ⟨_, _, _, transfer B A M, Transfer.isTransfer B A M efficient secure.correct batch, fun _ => rfl,
    fun t μ σ perfect => ?_, fun uniform => Transfer.choice_is_hidden B A M uniform hm⟩
  exact le_antisymm (by simpa [perfect] using Transfer.error_le B A M t μ σ) (protocol_error_nonneg _)

/-- **Theorem 5.1(c).** -/
theorem encryption_from_compiler : EncryptionFromCompiler := by
  intro s p G efficient secure compiler
  obtain ⟨m, batch⟩ := secure.exists_secureBatch efficient
  have hm := batch.size
  have hG := efficient.hostile
  obtain ⟨PK⟩ := Spelling.nonempty fun t => Fin (m t) → (G t).PublicKey
  obtain ⟨SK⟩ := Spelling.nonempty fun t => Fin (m t) → (G t).SecretKey
  obtain ⟨C⟩ := Spelling.nonempty fun t => (Fin (m t) → (G t).Transcript) × F2
  refine ⟨_, _, _, encryption PK SK C, encryption_isEncryption PK SK C efficient secure.correct compiler batch,
    fun t perfect => ?_⟩
  simpa [perfect] using encryption_correct PK SK C (compiler t)

/-- **Theorem 1.1.** -/
theorem key_hiding_gives_public_keys : KeyHidingGivesPublicKeys := by
  rintro s ⟨p, G, efficient, secure, compiler⟩
  obtain ⟨_, _, _, E, encrypts, -⟩ := encryption_from_compiler s p G efficient secure compiler
  obtain ⟨_, _, _, T, transfers, -⟩ := transfer_from_generator s p G efficient secure
  exact ⟨⟨_, _, _, E, encrypts⟩, _, _, _, T, transfers⟩

end WhiteBox
