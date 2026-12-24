import Agree.Fips180
import Standards.Rfc2104.Lemmas
import VerifiedGarbage.Spec.Hmac

/-! RFC 2104. The outside HMAC takes a hash function without a limit on the length of its input. -/
namespace Agree.Rfc2104
open Standards Standards.Rfc2104 Standards.Fips180 VG.Spec

/-- `G` is `H` wherever `H` is defined. -/
structure Same (G : Hmac.HashFunction) (H : Hash) : Prop where
  blockSize : G.blockSize = H.B
  hash : ∀ m h, G.hash m = (H m h).toList

theorem same_sha1 : Same Hmac.sha1 SHA1.bytes := ⟨rfl, Fips180.sha1⟩
theorem same_sha224 : Same Hmac.sha224 SHA224.bytes := ⟨rfl, Fips180.sha224⟩
theorem same_sha256 : Same Hmac.sha256 SHA256.bytes := ⟨rfl, Fips180.sha256⟩
theorem same_sha384 : Same Hmac.sha384 SHA384.bytes := ⟨rfl, Fips180.sha384⟩
theorem same_sha512 : Same Hmac.sha512 SHA512.bytes := ⟨rfl, Fips180.sha512⟩
theorem same_sha512_224 : Same Hmac.sha512_224 SHA512_224.bytes := ⟨rfl, Fips180.sha512_224⟩
theorem same_sha512_256 : Same Hmac.sha512_256 SHA512_256.bytes := ⟨rfl, Fips180.sha512_256⟩

/-- Every pair of hash functions that agree, and every key and text within the limit of ours. -/
theorem hmac {G H} (same : Same G H) (K text : Bytes) (h) : Hmac.hmac G K text = (HMAC H K text h).toList := by
  have := H.sizes
  have short (K : Bytes) (h) : Hmac.hmacBlockKey G (K ++ .replicate (H.B - K.length) 0) text =
      (HMAC.short H K text h).toList := by
    rw [HMAC.short_eq, ← same.hash]; simp only [← same.hash]; rfl
  simp only [Hmac.hmac, Hmac.blockKey, HMAC, same.blockSize]
  split
  · rw [same.hash K h.1, short]
  · rw [short]

end Agree.Rfc2104
