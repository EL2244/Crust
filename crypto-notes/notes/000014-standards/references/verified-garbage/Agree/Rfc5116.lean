import Agree.Sp80038c
import Agree.Sp80038d
import Standards.Rfc5116.Lemmas

/-! RFC 5116. The outside specifications have GCM and CCM and no interface, so the theorems give the four algorithms
of section 5 in terms of the outside modes, which keep the tag apart from the rest of the ciphertext. -/
namespace Agree.Rfc5116
open Standards Standards.Rfc5116 Standards.Fips197 Agree.Sp80038a
open VG.Spec

/-- The two parts of a ciphertext as one string. -/
abbrev join (C : Bytes × Bytes) : Bytes := C.1 ++ C.2

/-- Decryption of one string by a function that takes its last `t` octets apart. -/
abbrev apart (t : Nat) (C : Bytes) (f : Bytes → Bytes → Option Bytes) : Option Bytes :=
  if C.length < t then none else f (C.take (C.length - t)) (C.drop (C.length - t))

private theorem octets {n k : Nat} {x : Option Bytes} {X : Option (Vector Bool n)} (l : n = 8 * k)
    (e : X.map (·.toList) = x.map bitsOfBytesMsb) :
    (X.bind fun P => some (bytesOfBitsMsb (P.cast l)).toList) = x := by
  cases x <;> cases X <;> simp_all [bytesOfBitsMsb_eq_iff, Vector.toList_cast]

instance : Sp80038d.TagLength (8 * 16) := inferInstanceAs (Sp80038d.TagLength 128)

variable {CIPH_K : Block → Block} (N P A C : Bytes)

section
variable {ciph : Gcm.Block → Gcm.Block} (hc : ∀ x, bitsMsb (ciph x) = onBits CIPH_K (bitsMsb x))
include hc

/-- Every cipher, and all inputs of the lengths in 5.1. -/
theorem encryptGCM (h) : join (Gcm.encrypt ciph 16 N P A) = encryptGCM CIPH_K N P A h := by
  have := Sp80038d.encrypt hc lengthsGCM 16 N P A (by simp [lengthsGCM]; omega)
  rw [eq_comm, Standards.Rfc5116.encryptGCM, bytesOfBitsMsb_eq_iff, bitsOfBytesMsb_append, Vector.toList_cast,
    Vector.toList_append]
  exact congrArg (fun C : Bits × Bits => C.1 ++ C.2) this.symm

/-- Every cipher, and all inputs of the lengths in 5.1. -/
theorem decryptGCM (h : N.length = 12 ∧ A.length ≤ 2 ^ 61 - 1 ∧ C.length ≤ 2 ^ 36 - 16) :
    apart 16 C (Gcm.decryptWith ciph (ciph 0) 16 N · A ·) = decryptGCM CIPH_K N A C := by
  unfold apart Standards.Rfc5116.decryptGCM
  split
  · rfl
  · exact (octets _ (Sp80038d.decryptWith hc lengthsGCM 16 N (C.take (C.length - 16)) A _
      (by simp [lengthsGCM]; omega)).symm).symm

end

section
variable {ciph : Ccm.Cipher} (hc : SameFunction ciph (onBits CIPH_K)) (t q : Nat) [Sp80038c.Parameters t q]
include hc

/-- Every cipher, all parameters and all inputs that A.1 of SP 800-38C admits. -/
theorem encryptCCM (h) : join (Ccm.encryptWith ciph t N P A) = encryptCCM CIPH_K t q N P A h := by
  rw [eq_comm, Standards.Rfc5116.encryptCCM, bytesOfBitsMsb_eq_iff, Vector.toList_cast]
  exact (Sp80038c.encryptWith t q hc ..).symm

/-- Every cipher, all parameters and all inputs that A.1 of SP 800-38C admits. -/
theorem decryptCCM (h : N.length + q = 15 ∧ A.length < 2 ^ 64 ∧ C.length - t < 2 ^ (8 * q)) :
    apart t C (Ccm.decryptWith ciph t N · A ·) = decryptCCM CIPH_K t q N A C := by
  refine (octets _ ((Sp80038c.decryptWith t q hc N A C).trans ?_)).symm
  have := (Sp80038c.inputs t q N A (length_bitsOfBytesMsb _)).1
    (valid_octets (P := C.take (C.length - t)) ⟨h.1, by simpa using h.2.2, h.2.1⟩)
  unfold apart
  split <;> split <;> simp_all
  omega

end

private theorem aes {Nk Nr : Nat} [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (x : Gcm.Block) :
    bitsMsb (Gcm.aes key x) = onBits (n := 16) (CIPHER · Nr (KEYEXPANSION Nk key)) (bitsMsb x) := Sp80038d.aes key x

/-! ## The four algorithms -/

/-- 5.1, on every key and all inputs within its limits. -/
theorem AEAD_AES_128_GCM (K : Vector Byte 16) :
    (∀ h, join (Gcm.aesGcmEncrypt K 16 N P A) = AEAD_AES_128_GCM.encrypt K N P A h) ∧
    ∀ h, apart 16 C (Gcm.decryptWith (Gcm.aes K) (Gcm.aes K 0) 16 N · A ·) = AEAD_AES_128_GCM.decrypt K N A C h :=
  ⟨fun _ => encryptGCM N P A (aes (Nk := 4) K) (by bound),
    fun _ => decryptGCM N A C (aes (Nk := 4) K) (by bound)⟩

/-- 5.2, on every key and all inputs within its limits. -/
theorem AEAD_AES_256_GCM (K : Vector Byte 32) :
    (∀ h, join (Gcm.aesGcmEncrypt K 16 N P A) = AEAD_AES_256_GCM.encrypt K N P A h) ∧
    ∀ h, apart 16 C (Gcm.decryptWith (Gcm.aes K) (Gcm.aes K 0) 16 N · A ·) = AEAD_AES_256_GCM.decrypt K N A C h :=
  ⟨fun _ => encryptGCM N P A (aes (Nk := 8) K) (by bound),
    fun _ => decryptGCM N A C (aes (Nk := 8) K) (by bound)⟩

/-- 5.3, on every key and all inputs within its limits. -/
theorem AEAD_AES_128_CCM (K : Vector Byte 16) :
    (∀ h, join (Ccm.encryptWith (Ccm.aes K) 16 N P A) = AEAD_AES_128_CCM.encrypt K N P A h) ∧
    ∀ h, apart 16 C (Ccm.decryptWith (Ccm.aes K) 16 N · A ·) = AEAD_AES_128_CCM.decrypt K N A C h :=
  ⟨fun _ => encryptCCM N P A (Sp80038c.aes (Nk := 4) K) 16 3 (by bound),
    fun _ => decryptCCM N A C (Sp80038c.aes (Nk := 4) K) 16 3 (by bound)⟩

/-- 5.4, on every key and all inputs within its limits. -/
theorem AEAD_AES_256_CCM (K : Vector Byte 32) :
    (∀ h, join (Ccm.encryptWith (Ccm.aes K) 16 N P A) = AEAD_AES_256_CCM.encrypt K N P A h) ∧
    ∀ h, apart 16 C (Ccm.decryptWith (Ccm.aes K) 16 N · A ·) = AEAD_AES_256_CCM.decrypt K N A C h :=
  ⟨fun _ => encryptCCM N P A (Sp80038c.aes (Nk := 8) K) 16 3 (by bound),
    fun _ => decryptCCM N A C (Sp80038c.aes (Nk := 8) K) 16 3 (by bound)⟩

/-- The limits of 5.3 and 5.4 are the outside conditions on lengths, for a nonce of 12 octets and a tag of 16. -/
theorem limitsCCM (a p : Nat) : Ccm.valid 16 12 a p ↔
    p ≤ Standards.Rfc5116.AEAD_AES_128_CCM.P_MAX ∧ a ≤ Standards.Rfc5116.AEAD_AES_128_CCM.A_MAX := by
  simp [Ccm.valid, Ccm.tagLenOk, Ccm.nonceLenOk]; omega

end Agree.Rfc5116
