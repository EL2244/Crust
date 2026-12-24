import Agree.Rfc2104
import Agree.Sp80038a
import Standards.Rfc8018.Lemmas
import VerifiedGarbage.Spec.Pbkdf2

/-! RFC 8018. The outside specification has PBKDF2, over a pseudorandom function that is already keyed with the
password and takes texts of any length. It also takes `c = 0` and `dkLen = 0`, which the text does not. The schemes
of B.2.5 and B.3 are compared with the outside CBC and HMAC. -/
namespace Agree.Rfc8018
open Standards Standards.Rfc8018 Standards.Fips180 VG.Spec
open Standards.Rfc8017 (Positive)
variable {α : Type} {m n : Nat}

theorem flatMap_range (g : Nat → List α) (G : Vector (Vector α m) n) (e : ∀ i (h : i < n), g i = G[i].toList) :
    (List.range n).flatMap g = G.flatten.toList := by
  have : G.flatten.toList = (G.toList.map (·.toList)).flatten := by simp [Vector.flatten, Function.comp_def]; rfl
  rw [this, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) fun i h _ => by simpa using e i (by simpa using h))

/-- Every pair of strings of one length. -/
theorem xorBytes (X Y : Vector Byte n) : Pbkdf2.xorBytes X.toList Y.toList = (X ^^^ Y).toList :=
  Vector.toList_zipWith.symm

/-- Every `i < 2^32`. -/
theorem int (i h) : Pbkdf2.int i = (INT i h).toList := by
  rw [INT, ← Fips180.bytesBE_eq]
  simp [Pbkdf2.int, List.range_succ, BitVec.toNat_eq, Nat.shiftRight_eq_div_pow]

/-! ## 5.2 PBKDF2 -/

/-- `prf` is `PRF (P, ·)` wherever that is defined. -/
abbrev Keyed (prf : Bytes → Bytes) (PRF : PRF) (P : Bytes) : Prop := ∀ X h, prf X = (PRF P X h).toList

section
variable {prf : Bytes → Bytes} {PRF : PRF} {P : Bytes} (keyed : Keyed prf PRF P) (S : Bytes) (c dkLen : Positive)
include keyed

/-- Every input that the text admits. -/
theorem F (i h) : Pbkdf2.F prf S c i = (F PRF P S c i h).toList := by
  have loop (k j : Nat) : Pbkdf2.iterate prf k (U PRF P S i h (j + 1))[j].toList
      (Standards.Rfc8018.F PRF P S ⟨j + 1, by omega⟩ i h).toList =
      (Standards.Rfc8018.F PRF P S ⟨j + 1 + k, by omega⟩ i h).toList := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      have := PRF.sizes
      rw [Pbkdf2.iterate, keyed _ (by bound), xorBytes, ← getElem_U_of_lt _ _ _ (show j < j + 1 + 1 by omega),
        ← getElem_U_succ _ _ _ (Nat.lt_succ_self _), ← F_succ PRF P S ⟨j + 1, by omega⟩, ih]
      simp only [Nat.add_assoc, Nat.add_comm 1 k]
  obtain ⟨c, hc⟩ := c
  have := loop (c - 1) 0
  rw [getElem_U_zero, F_one] at this
  rw [Pbkdf2.F, int i h.2.2, keyed _ (by bound), this]
  simp only [show 0 + 1 + (c - 1) = c by omega]

/-- Every password and salt that `PRF` takes, and every positive `c` and `dkLen`, with the refusal of step 1. -/
theorem pbkdf2 (h : P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax) :
    Pbkdf2.pbkdf2 prf PRF.hLen S c dkLen = (PBKDF2 PRF P S c dkLen).map (·.toList) := by
  have some := isSome_PBKDF2 PRF P S c dkLen
  cases e : PBKDF2 .. <;> simp [e, h] at some
  · exact if_yes some ..
  have : ceilDiv dkLen PRF.hLen ≤ 2 ^ 32 - 1 := ceilDiv_le some
  have := le_ceilDiv_mul dkLen PRF.hLen
  have := PRF.hLen.2
  simp only [Pbkdf2.pbkdf2, if_no (Nat.not_lt.2 some), Option.map_some, Option.some.injEq,
    show (dkLen + PRF.hLen - 1) / PRF.hLen = ceilDiv dkLen PRF.hLen from congrArg (· / _) (by omega)]
  rw [flatMap_range _ (.ofFn fun k => Standards.Rfc8018.F PRF P S c (k + 1)) fun k _ => by simpa using F keyed S c _ _]
  refine List.ext_getElem (by simp; omega) fun k _ hk => ?_
  have hk : k < dkLen := by simpa using hk
  have : k / PRF.hLen < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp [getElem_PBKDF2 PRF P S e k hk (by omega)]

end

/-- The outside function refuses exactly the lengths that step 1 refuses. -/
theorem pbkdf2_none (prf hLen S c dkLen) : Pbkdf2.pbkdf2 prf hLen S c dkLen = none ↔ dkLen > (2 ^ 32 - 1) * hLen := by
  simp [Pbkdf2.pbkdf2]

/-- Beyond the text, the outside function treats `c = 0` as `c = 1`, and derives the empty key. -/
theorem pbkdf2_zero (prf hLen S c dkLen) : Pbkdf2.pbkdf2 prf hLen S 0 dkLen = Pbkdf2.pbkdf2 prf hLen S 1 dkLen ∧
    Pbkdf2.pbkdf2 prf hLen S c 0 = some [] := ⟨rfl, by simp [Pbkdf2.pbkdf2]⟩

/-! ## B.1 Pseudorandom functions -/

section
open Agree.Rfc2104
variable {G : Hmac.HashFunction} {H : Hash} (same : Same G H) (P S : Bytes) (c dkLen : Positive)

include same in
/-- HMAC over hash functions that agree, on every password and salt within the limit of ours. -/
theorem pbkdf2_hmac (h : P.length < H.max ∧ H.B + S.length + 4 < H.max) :
    Pbkdf2.pbkdf2 (Hmac.hmac G P) H.L S c dkLen = (PBKDF2 (HMAC.PRF H) P S c dkLen).map (·.toList) :=
  pbkdf2 (PRF := HMAC.PRF H) (fun _ _ => hmac same _ _ (by bound)) S c dkLen (by bound)

/-- The seven identifiers name hash functions that agree with those of the outside HMAC. -/
theorem prfs : ∀ x ∈ [(id_hmacWithSHA1, Hmac.sha1), (id_hmacWithSHA224, Hmac.sha224), (id_hmacWithSHA256, Hmac.sha256),
    (id_hmacWithSHA384, Hmac.sha384), (id_hmacWithSHA512, Hmac.sha512), (id_hmacWithSHA512_224, Hmac.sha512_224),
    (id_hmacWithSHA512_256, Hmac.sha512_256)],
    ∃ H, PBKDF2_PRFs ⟨x.1, some .null⟩ = some (HMAC.PRF H) ∧ Same x.2 H := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl, same_sha1⟩, ⟨_, rfl, same_sha224⟩, ⟨_, rfl, same_sha256⟩, ⟨_, rfl, same_sha384⟩, ⟨_, rfl, same_sha512⟩,
    ⟨_, rfl, same_sha512_224⟩, ⟨_, rfl, same_sha512_256⟩⟩

/-- Every password and salt within the limit of SHA-256. -/
theorem pbkdf2HmacSha256 (h : P.length < 2 ^ 61 ∧ 64 + S.length + 4 < 2 ^ 61) :
    Pbkdf2.pbkdf2HmacSha256 P S c dkLen = (PBKDF2 (HMAC.PRF SHA256.bytes) P S c dkLen).map (·.toList) :=
  pbkdf2_hmac same_sha256 P S c dkLen h

/-! ## B.2.5 and B.3 -/

include same in
/-- Every key and message within the limit of the hash function. -/
theorem mac (DK : Vector Byte dkLen) (M T : Bytes) (h : dkLen.val < H.max ∧ H.B + M.length < H.max) :
    (HMAC.MAC H dkLen).generate DK M = some (Hmac.hmac G DK.toList M) ∧
    (HMAC.MAC H dkLen).verify DK M T = decide (Hmac.hmac G DK.toList M = T) := by
  have e := (HMAC.MAC_generate H dkLen DK M h).trans (congrArg some (hmac same ..).symm)
  exact ⟨e, Bool.eq_iff_iff.2 ((HMAC.MAC_exact H dkLen DK M T).trans (by rw [e]; simp))⟩

end

section
open Agree.Sp80038a (SameFunction cbcEncrypt cbcDecrypt whole blocks)
variable {dkLen : Positive} {cipher : BlockCipher dkLen 16} {K : Vector Byte dkLen} (IV : Vector Byte 16) (X : Bytes)

/-- Every cipher on 16 octets and every message. The outside specification has no padding, so it is given ours. -/
theorem cbcPad_encrypt {ciph} (hc : SameFunction ciph (onBits (cipher.encrypt K))) :
    (CBC_Pad 16 dkLen cipher IV).encrypt K X = (Cbc.encrypt ciph IV.toList (Cbc.blocks (X ++ PS 16 X))).flatten := by
  have := length_PS 16 X
  apply bitsOfBytesMsb_inj
  exact (bits_inOctets 16 _ IV _ this rfl (by simp) (by rw [length_bitsOfBytesMsb]; omega) (by omega)).trans
    (cbcEncrypt hc (whole IV) (blocks _ _) _).flatten.symm

/-- Every ciphertext of one or more whole blocks. Ours refuses the others. -/
theorem cbcPad_decrypt {ciph} (hc : SameFunction ciph (onBits (cipher.decrypt K)))
    (h : 0 < X.length ∧ X.length % 16 = 0) :
    (CBC_Pad 16 dkLen cipher IV).decrypt K X = separate 16 (Cbc.decrypt ciph IV.toList (Cbc.blocks X)).flatten := by
  refine (dif_no (by omega) ..).trans (congrArg _ (bitsOfBytesMsb_inj ?_))
  exact (bits_inOctets 16 _ IV _ h rfl (by simp) (by rw [length_bitsOfBytesMsb]; omega) (by omega)).trans
    (cbcDecrypt hc (whole IV) (blocks _ _) _).flatten.symm

/-- `scheme` is the outside AES-CBC with our padding. -/
def AesCbc (scheme : EncryptionScheme) : Prop := ∀ K X,
  scheme.encrypt K X = (Cbc.encrypt (Cbc.aes K.toList) IV.toList (Cbc.blocks (X ++ PS 16 X))).flatten ∧
  (0 < X.length ∧ X.length % 16 = 0 →
    scheme.decrypt K X = separate 16 (Cbc.decrypt (Cbc.aesInv K.toList) IV.toList (Cbc.blocks X)).flatten)

/-- Every key and initialization vector. -/
theorem aesCbcPad : AesCbc IV (AES128_CBC_Pad IV) ∧ AesCbc IV (AES192_CBC_Pad IV) ∧ AesCbc IV (AES256_CBC_Pad IV) :=
  ⟨fun K X => ⟨cbcPad_encrypt IV X (Sp80038a.aes (Nk := 4) K).1, cbcPad_decrypt IV X (Sp80038a.aes (Nk := 4) K).2⟩,
   fun K X => ⟨cbcPad_encrypt IV X (Sp80038a.aes (Nk := 6) K).1, cbcPad_decrypt IV X (Sp80038a.aes (Nk := 6) K).2⟩,
   fun K X => ⟨cbcPad_encrypt IV X (Sp80038a.aes (Nk := 8) K).1, cbcPad_decrypt IV X (Sp80038a.aes (Nk := 8) K).2⟩⟩

end

end Agree.Rfc8018
