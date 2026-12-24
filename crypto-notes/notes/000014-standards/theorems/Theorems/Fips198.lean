import Standards.Basic.Lsb
import Standards.Fips180.Lemmas
import Standards.Fips198.Lemmas
import Standards.Fips202.Fast

/-! FIPS 198-1 and RFC 2104 agree for hash functions on bits, in either bit order, but for truncation within a byte. -/
namespace Standards.Fips198
section
variable {B L max : Nat} (H : HashFunction B L) (hm : 8 * max ≤ 2 ^ B) (sizes : 0 < L ∧ L ≤ B ∧ B + L < max)
  (K text : Bytes)

theorem HMAC_Msb (hK h h') : (HMAC bitsMsb (@H) (bitsOfBytesMsb K) (bitsOfBytesMsb text) hK h).toList =
    bitsOfBytesMsb (Rfc2104.HMAC (.ofBitsMsb B L max (fun M _ => H M) sizes) K text h') :=
  HMAC_eq_Rfc2104 (fun _ _ => by ext; simp) (.ofBitsMsb B L max (fun M _ => H M) sizes) (@H)
    (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) K text hK h h'

theorem HMAC_Lsb (hK h h') : (HMAC bitsLsb (@H) (bitsOfBytesLsb K) (bitsOfBytesLsb text) hK h).toList =
    bitsOfBytesLsb (Rfc2104.HMAC (.ofBitsLsb B L max (fun M _ => H M) sizes) K text h') :=
  HMAC_eq_Rfc2104 (fun _ _ => by ext; simp) (.ofBitsLsb B L max (fun M _ => H M) sizes) (@H)
    (fun _ _ _ => (bitsOfBytesLsb_bytesOfBitsLsb _).symm) K text hK h h'

/-- On every key and text that RFC 2104 takes with `G`, FIPS 198-1 takes them with `H` and gives the same. -/
def Agrees (bits : BitOrder) (G : Hash) (H : HashFunction G.B G.L) : Prop := ∀ K text h, ∃ hK h',
  (HMAC bits (@H) (string bits K) (string bits text) hK h').toList = string bits (Rfc2104.HMAC G K text h)

theorem agrees_Msb : Agrees bitsMsb (.ofBitsMsb B L max (fun M _ => H M) sizes) @H := fun K text h =>
  ⟨by simp at *; omega, by simp at *; omega, HMAC_Msb (@H) hm sizes K text _ _ h⟩

theorem agrees_Lsb : Agrees bitsLsb (.ofBitsLsb B L max (fun M _ => H M) sizes) @H := fun K text h =>
  ⟨by simp at *; omega, by simp at *; omega, HMAC_Lsb (@H) hm sizes K text _ _ h⟩

end

open Fips180 in
theorem agrees_Fips180 : Agrees bitsMsb SHA1.bytes @SHA1 ∧ Agrees bitsMsb SHA224.bytes @SHA224 ∧
    Agrees bitsMsb SHA256.bytes @SHA256 ∧ Agrees bitsMsb SHA384.bytes @SHA384 ∧ Agrees bitsMsb SHA512.bytes @SHA512 ∧
    Agrees bitsMsb SHA512_224.bytes @SHA512_224 ∧ Agrees bitsMsb SHA512_256.bytes @SHA512_256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact agrees_Msb _ (by decide) _

open Fips202 in
/-- With the block sizes in Table 3 of FIPS 202. These functions have no limit, and `2^64` bytes stands for one. -/
theorem agrees_Fips202 :
    Agrees bitsLsb (.ofBitsLsb SHA3_224.B 28 (2 ^ 64) fun M _ => SHA3_224 M) (fun M _ => SHA3_224 M) ∧
    Agrees bitsLsb (.ofBitsLsb SHA3_256.B 32 (2 ^ 64) fun M _ => SHA3_256 M) (fun M _ => SHA3_256 M) ∧
    Agrees bitsLsb (.ofBitsLsb SHA3_384.B 48 (2 ^ 64) fun M _ => SHA3_384 M) (fun M _ => SHA3_384 M) ∧
    Agrees bitsLsb (.ofBitsLsb SHA3_512.B 64 (2 ^ 64) fun M _ => SHA3_512 M) (fun M _ => SHA3_512 M) :=
  have agrees (B L) (H : Bits → Vector Bool (8 * L)) (h : 8 * 2 ^ 64 ≤ 2 ^ B) (sizes) :
    Agrees bitsLsb (.ofBitsLsb B L (2 ^ 64) (fun M _ => H M) sizes) (fun M _ => H M) := agrees_Lsb (fun M _ => H M) h _
  ⟨agrees _ 28 _ (by decide) _, agrees _ 32 _ (by decide) _, agrees _ 48 _ (by decide) _, agrees _ 64 _ (by decide) _⟩

/-- The limit on `text` is what the limits of FIPS 180-4 leave after one block. -/
theorem limit_Fips180 (n : Nat) :
    (n < 2 ^ 64 - 8 * 64 ↔ 512 + n < 2 ^ 64) ∧ (n < 2 ^ 128 - 8 * 128 ↔ 1024 + n < 2 ^ 128) := by omega

variable (K text : Bytes)

/-- With the most significant bit first, the two documents keep the same bits. -/
theorem truncate_Msb (G : Hash) (MAC : Vector Bool (8 * G.L)) (h) (e : MAC.toList = bitsOfBytesMsb (Rfc2104.HMAC G K text h))
    (n : Nat) (hn) : truncate n MAC hn = Rfc2104.HMAC_t G n K text h hn := by
  simp only [truncate, Rfc2104.HMAC_t, e]

/-- With the least significant bit first, they keep the same whole bytes. -/
theorem truncate_Lsb (G : Hash) (MAC : Vector Bool (8 * G.L)) (h) (e : MAC.toList = bitsOfBytesLsb (Rfc2104.HMAC G K text h))
    (n : Nat) (hn) : bytesOfBitsLsb (truncate (8 * n) MAC hn) = bytesOfBitsMsb (Rfc2104.HMAC_t G (8 * n) K text h hn) := by
  have := G.sizes
  refine Vector.toList_inj.1 (.trans (b := (Rfc2104.HMAC G K text h).toList.take n) (bitsOfBytesLsb_inj ?_)
    (bitsOfBytesMsb_inj ?_))
  · rw [bitsOfBytesLsb_bytesOfBitsLsb, bitsOfBytesLsb_take, ← e]; rfl
  · rw [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_take]; rfl

/-- Within a byte they keep bits from opposite ends. -/
theorem getElem_truncate_Lsb (G : Hash) (MAC : Vector Bool (8 * G.L)) (h)
    (e : MAC.toList = bitsOfBytesLsb (Rfc2104.HMAC G K text h)) (n : Nat) (hn) (i : Nat) (hi : i < n) :
    (truncate n MAC hn)[i] = (Rfc2104.HMAC G K text h)[i / 8][i % 8] ∧
      (Rfc2104.HMAC_t G n K text h hn)[i] = (Rfc2104.HMAC G K text h)[i / 8][7 - i % 8] := by
  simp [truncate, Rfc2104.HMAC_t, e, getElem_bitsOfBytesLsb, getElem_bitsOfBytesMsb]

section
open Fips202
attribute [local irreducible] HMAC Rfc2104.HMAC_t truncate SHA3_256

private theorem inner (h) : let G := SHA3_256.bytes (2 ^ 64); G (Rfc2104.padded G.B [] 0x36 ++ []) h =
    bytesBE (n := 32) 0xb51542ff1c2f4a94c387c0cad7aabf6bcde2b12d8613a8711e907d8bff734ed9 := by
  simp only [SHA3_256, Fast.KECCAK_eq]; decide +kernel

private theorem outer (h) : Rfc2104.HMAC (SHA3_256.bytes (2 ^ 64)) [] [] h =
    bytesBE (n := 32) 0xe841c164e5b4f10c9f3985587962af72fd607a951196fc92fb3a5251941784ea := by
  rw [Rfc2104.HMAC, dif_no (by decide), Rfc2104.HMAC.short_eq, Rfc2104.hash_congr _ (congrArg _ (congrArg _ (inner _)))]
  simp only [SHA3_256, Fast.KECCAK_eq]; decide +kernel

attribute [local irreducible] Rfc2104.HMAC

/-- These differ for HMAC with SHA3-256, the empty key, the empty text and one bit. -/
theorem truncate_Lsb_ne : ∃ hK h h',
    truncate 1 (HMAC (B := SHA3_256.B) (L := 32) bitsLsb (fun M _ => SHA3_256 M) [] [] hK h) (by decide) ≠
      Rfc2104.HMAC_t (SHA3_256.bytes (2 ^ 64)) 1 [] [] h' (by decide) := by
  obtain ⟨hK, h, agrees⟩ := agrees_Fips202.2.1 [] [] (by decide)
  refine ⟨hK, h, by decide, fun e => ?_⟩
  have bit := getElem_truncate_Lsb [] [] (SHA3_256.bytes (2 ^ 64)) _ (by decide) agrees 1 (by decide) 0 (by decide)
  have := bit.1.symm.trans ((congrArg (·[0]) e).trans bit.2)
  rw [outer] at this; exact absurd this (by decide +kernel)

end

/-- The key is needed only for the two values of `start`, which `Fips180.SHA256_resumes` and its like give. -/
theorem HMAC_precomputed {B L : Nat} (H : HashFunction B L) {S : Type} {start : Vector Bool (8 * B) → S} {resume}
    (hH : Fips180.Resumes (@H) start resume) (bits : BitOrder) (K text : Bits) (hK h) : HMAC bits (@H) K text hK h =
      resume (start (K0 (@H) K ^^^ opad bits B))
        (resume (start (K0 (@H) K ^^^ ipad bits B)) text (by bound)) (by bound) := by
  rw [HMAC_eq, ← hH _ _ (by bound)]
  exact hash_congr _ (by rw [Vector.toList_append, hH]) _

end Standards.Fips198
