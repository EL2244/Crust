import Standards.Fips180.Lemmas
import Standards.Rfc2104.Lemmas

/-! The sizes and strings of section 2, and HMAC from the two intermediate results of section 4. -/
namespace Standards.Rfc2104
open Fips180

theorem sizes_SHA1 : SHA1.bytes.B = 64 ∧ SHA1.bytes.L = 20 := ⟨rfl, rfl⟩

theorem ipad_ne_opad (H : Hash) : ipad H.B ≠ opad H.B := fun e => by
  have := H.sizes
  simpa [ipad, opad] using congrArg (·[0]'(by omega)) e

/-- The block `K XOR ipad` or `K XOR opad`, as bits. -/
def keyBlock (B : Nat) (K : Bytes) (c : Byte) (h : K.length ≤ B) : Vector Bool (8 * B) :=
  first (8 * B) (bitsOfBytesMsb (padded B K c)) (by simp [length_padded h])

/-- The key is needed only for the two values of `start`. -/
theorem HMAC_precomputed {S : Type} {B L max : Nat} {H : (M : Bits) → M.length < 8 * max → Vector Bool (8 * L)}
    {start : Vector Bool (8 * B) → S} {resume} (hH : Resumes H start resume) (sizes) (K text : Bytes)
    (h : K.length ≤ B ∧ B + text.length < max) :
    HMAC.short (.ofBitsMsb B L max H sizes) K text h = bytesOfBitsMsb (resume (start (keyBlock B K 0x5C h.1))
      (resume (start (keyBlock B K 0x36 h.1)) (bitsOfBytesMsb text) (by bound)) (by bound)) := by
  have go (c) (Y : Bytes) (Y' : Bits) (e : bitsOfBytesMsb Y = Y') (h₁ h₂) :
      H (bitsOfBytesMsb (padded B K c ++ Y)) h₁ = resume (start (keyBlock B K c h.1)) Y' h₂ := by
    have block : bitsOfBytesMsb (padded B K c ++ Y) = (keyBlock B K c h.1).toList ++ Y' := by
      simp [keyBlock, List.take_of_length_le, length_padded h.1, e]
    simp only [block]
    exact hH ..
  rw [HMAC.short_eq]
  exact congrArg bytesOfBitsMsb (go _ _ _
    ((bitsOfBytesMsb_bytesOfBitsMsb _).trans (congrArg Vector.toList (go _ _ _ rfl _ _))) _ _)

attribute [local irreducible] SHA256 SHA256.hashComputation HMAC.short bytesOfBitsMsb in
/-- For SHA-256 the two values are hash values after one block. The other functions of FIPS 180-4 are alike. -/
theorem HMAC_SHA256_precomputed : ∃ digest : Vector (Word 32) 8 → Vector Bool 256,
    ∀ (K text : Bytes) (h : K.length ≤ 64 ∧ 64 + text.length < 2 ^ 61),
    let IV (c : Byte) := SHA256.hashComputation SHA256.H0 (parse512 (keyBlock 64 K c h.1))
    let inner := digest (SHA256.hashComputation (IV 0x36) (rest512 (bitsOfBytesMsb text) (by simp; omega)))
    HMAC.short SHA256.bytes K text h =
      bytesOfBitsMsb (n := 32) (digest (SHA256.hashComputation (IV 0x5C) (rest512 inner (by simp)))) :=
  have ⟨digest, h⟩ := SHA256_resumes
  ⟨digest, HMAC_precomputed (B := 64) (L := 32) (max := 2 ^ 61) (H := @SHA256) h (by decide)⟩

end Standards.Rfc2104
