import Agree.Rfc2104
import Standards.Fips198.Lemmas

/-! FIPS 198-1. The outside HMAC takes whole bytes. -/
namespace Agree.Fips198
open Standards Standards.Fips198 Standards.Fips180 VG.Spec Agree.Rfc2104

/-- Every order of bits, and every `F` on bits that is `H` on whole bytes. -/
theorem hmac {G H} (same : Same G H) {bits : BitOrder} (lin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y)
    (F : HashFunction H.B H.L) (hF : ∀ M h h', (F (string bits M) h).toList = string bits (H M h'))
    (K text : Bytes) (hK h) (h' : K.length < H.max ∧ H.B + text.length < H.max) :
    string bits (Hmac.hmac G K text) = (HMAC bits (@F) (string bits K) (string bits text) hK h).toList := by
  rw [HMAC_eq_Rfc2104 lin H (@F) hF K text hK h h', Rfc2104.hmac same]

theorem bitsMsb_xor (x y : Byte) : bitsMsb (x ^^^ y) = bitsMsb x ^^^ bitsMsb y := by ext; simp

/-! The functions of FIPS 180-4, on every key and text of whole bytes that the standard admits. -/
theorem hmac_sha1 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha1 K text) =
    (HMAC (B := 64) (L := 20) bitsMsb (@SHA1) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha1 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha224 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha224 K text) =
    (HMAC (B := 64) (L := 28) bitsMsb (@SHA224) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha224 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha256 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha256 K text) =
    (HMAC (B := 64) (L := 32) bitsMsb (@SHA256) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha256 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha384 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha384 K text) =
    (HMAC (B := 128) (L := 48) bitsMsb (@SHA384) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha384 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha512 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha512 K text) =
    (HMAC (B := 128) (L := 64) bitsMsb (@SHA512) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha512 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha512_224 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha512_224 K text) =
    (HMAC (B := 128) (L := 28) bitsMsb (@SHA512_224) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha512_224 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)
theorem hmac_sha512_256 (K text : Bytes) (hK h) : bitsOfBytesMsb (Hmac.hmac Hmac.sha512_256 K text) =
    (HMAC (B := 128) (L := 32) bitsMsb (@SHA512_256) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList :=
  hmac same_sha512_256 bitsMsb_xor _ (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h
    (by simp at hK h ⊢; omega)

end Agree.Fips198
