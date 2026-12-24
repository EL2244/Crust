import Standards.Rfc5869.Lemmas
import Standards.Sp80056c
import Standards.Sp800135.Lemmas
import Theorems.Fips198

/-! IKE as the two-step method of SP 800-56C and as HKDF, instances of the premises, and the counts in the examples. -/
namespace Standards.Sp800135
open Sp800108 Sp80056c

/-- 3.3: the examples for `0x0X`, the ceiling, the floor and XOR, with 5.2 and 6.9 as fractions. -/
theorem examples : octet 0x02 = [0, 0, 0, 0, 0, 0, 1, 0] ∧ ceilDiv 5 1 = 5 ∧ ceilDiv 52 10 = 6 ∧
    SRTP.DIV 5#8 1 = 5 ∧ SRTP.DIV 69#8 10 = 6 ∧ (#v[1, 0] ^^^ #v[1, 1] : Vector Bool 2) = #v[0, 1] := by
  decide +kernel

/-- A function from Table 1 of SP 800-56C. -/
abbrev ofTable1 (hash : Sp80056c.ApprovedHash) : ApprovedHash :=
  ⟨hash.B, hash.L, fun x _ => hash.hash x fun m hm => by have := hash.sizes; grind,
    by have := hash.room; omega⟩

variable (hash : Sp80056c.ApprovedHash) (Ni Nr g : Bytes)

theorem extraction (salt) (h) : (Extraction.HMAC hash).MAC ⟨Ni ++ Nr, salt⟩ g =
    some ⟨IKEv2.SKEYSEED (ofTable1 hash) (bits Ni) (bits Nr) (bits g) h, by have := hash.room; bound⟩ := by
  have e : bits (Ni ++ Nr) = bits Ni ++ bits Nr := List.flatMap_append
  simp only [IKEv2.SKEYSEED, ← e]
  exact dif_yes (by simp at h; omega) ..

/-- 4.1.2: the nonces are the salt, and the counter follows the fixed data. -/
theorem IKEv2.twoStep (S n salt hS hn h) (h0 : 0 < n) :
    TwoStep.KDM (.HMAC hash) order (mode := .feedback (some {r := 8})) g ⟨n, [], ⟨[], S, []⟩, h0⟩ ⟨Ni ++ Nr, salt⟩ =
      some (prf_plus (ofTable1 hash) (SKEYSEED (ofTable1 hash) (bits Ni) (bits Nr) (bits g) hS) S n hn h) := by
  rw [TwoStep.KDM, extraction hash Ni Nr g salt hS]
  exact (dif_yes (by simp [optionalLength] at h ⊢; omega) ..).trans (prf_plus_eq (ofTable1 hash) _ S n hn h)

/-- 4.1.1, footnote 2, with a counter that starts at zero. -/
theorem IKEv1.twoStep (CKY_I CKY_R salt hS h) :
    let H := ofTable1 hash
    let (d, a, e) := SKEYID_dae H (SKEYID_signature H (bits Ni) (bits Nr) (bits g) hS) (bits g) CKY_I CKY_R h
    (TwoStep.KDM (.HMAC hash) order (mode := .feedback (some {r := 8, order i := bitsMsb (i - 1)})) g
      ⟨3 * (8 * hash.L), [], ⟨[], bits g ++ CKY_I ++ CKY_R, []⟩, by have := hash.room; omega⟩
      ⟨Ni ++ Nr, salt⟩).map (·.toList) = some (d ++ a ++ e).toList := by
  rw [TwoStep.KDM, extraction hash Ni Nr g salt hS]
  exact (congrArg _ (dif_yes (by simp [optionalLength] at h ⊢; omega) ..)).trans (SKEYID_dae_eq (ofTable1 hash) _ _ _ _ h)

/-- `prf+` is HKDF-Expand. -/
theorem IKEv2.prf_plus_eq_HKDF (H : ApprovedHash) {max : Nat} (hm : 8 * max ≤ 2 ^ H.B) (sizes) (K S : Bytes)
    (n hn h hL h') : (prf_plus H (bits K) (bits S) (8 * n) hn h).toList =
      bits (Rfc5869.HKDF_Expand (.ofBitsMsb H.B H.L max (fun M _ => H.HASH M) sizes) K S n hL h') := by
  have := H.sizes
  have := ceilDiv_le hn
  rw [prf_plus]
  generalize hT : terms _ = T
  have append (X Y : Bytes) : bits (X ++ Y) = bits X ++ bits Y := List.flatMap_append
  have one (x : Byte) : bits [x] = octet x := List.append_nil _
  have mac (x : Bits) (y : Bytes) (e : x = bits y) (hx hy) : (HMAC H (bits K) x hx).toList =
      bits (Rfc2104.HMAC (.ofBitsMsb H.B H.L max (fun M _ => H.HASH M) sizes) K y hy) := by
    subst e; exact Fips198.HMAC_Msb (@H.HASH) hm sizes K y _ (by simp only [bits] at hx; omega) hy
  have term (i : Nat) (hi) : (T[i]'hi).toList = bits (Rfc5869.T _ K S h' (i + 1) (by omega))[i].toList := by
    subst hT
    induction i with
    | zero =>
      rw [getElem_terms, Rfc5869.getElem_T_zero]
      exact mac _ _ (by rw [append, one]; rfl) (by bound) _
    | succ i ih =>
      rw [getElem_terms, Rfc5869.getElem_T_succ, Rfc5869.getElem_T_of_lt]
      exact mac _ _ (by rw [append, append, one, ← ih (by omega)]; simp [BitVec.ofNatLT_eq_ofNat])
        ⟨h.1, by simp only [List.length_append, Vector.length_toList, length_octet]; omega⟩ _
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have div : k / (8 * H.L) = k / 8 / H.L := (Nat.div_div_eq_div_mul ..).symm
  simp only [Vector.getElem_toList, getElem_leftmost, getElem_bitsOfBytesMsb, Rfc5869.getElem_HKDF_Expand]
  rw [← Vector.getElem_toList (by simpa using Nat.mod_lt _ (by omega))]
  simp only [term, getElem_bitsOfBytesMsb, div, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Vector.getElem_toList]

theorem TLS.P_hash_Msb (H : ApprovedHash) {max : Nat} (hm : 8 * max ≤ 2 ^ H.B) (sizes) (secret seed : Bytes) (n h hK h')
    (hn : ceilDiv n H.L < 2 ^ 32) :
    (DoublePipelineMode.KDF (family H) order none ⟨bits secret, hK⟩ ⟨[], bits seed, []⟩ (8 * n) h').map (·.toList) =
      some (bits (P_hash (.ofBitsMsb H.B H.L max (fun M _ => H.HASH M) sizes) secret seed n h)) :=
  P_hash_eq (fun _ _ => by ext; simp) (.ofBitsMsb H.B H.L max (fun M _ => H.HASH M) sizes) (@H.HASH)
    (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb _).symm) _ secret seed n h hK h' hn

/-- A function on bits in the place of MD5. -/
abbrev inPlace (MD5 : Bits → Vector Bool (8 * 16)) : ApprovedHash := ⟨64, 16, fun M _ => MD5 M, by decide⟩

/-! The premises hold for each function that the text names, on every secret and seed within its limit. -/

theorem TLS.P_MD5 (MD5) (secret seed : Bytes) (n : Nat)
    (h : secret.length < 2 ^ 61 ∧ 80 + seed.length < 2 ^ 61) (hn : n < 2 ^ 35) :
    (DoublePipelineMode.KDF (family (inPlace MD5)) order none ⟨bits secret, by bound⟩ ⟨[], bits seed, []⟩ (8 * n)
      (by simp [optionalLength]; omega)).map (·.toList) =
      some (bits (P_hash (limited fun M => bytesOfBitsMsb (MD5 (bits M))) secret seed n h)) := by
  have := P_hash_Msb (inPlace MD5) (max := 2 ^ 61) (by simp) (by simp) secret seed n h (by bound)
    (by simp [optionalLength]; omega) (by simp [ceilDiv]; omega)
  exact this

theorem TLS.P_SHA1 (secret seed : Bytes) (n : Nat)
    (h : secret.length < 2 ^ 61 ∧ 84 + seed.length < 2 ^ 61) (hn : n < 2 ^ 35) :
    (DoublePipelineMode.KDF (family SHA1) order none ⟨bits secret, by bound⟩ ⟨[], bits seed, []⟩ (8 * n)
      (by simp [optionalLength]; omega)).map (·.toList) = some (bits (P_hash Fips180.SHA1.bytes secret seed n h)) := by
  have := P_hash_Msb SHA1 (max := 2 ^ 61) (by decide) (by decide) secret seed n h (by bound)
    (by simp [optionalLength]; omega) (by simp [ceilDiv]; omega)
  exact this

theorem TLS.P_SHA256 (secret seed : Bytes) (n : Nat)
    (h : secret.length < 2 ^ 61 ∧ 96 + seed.length < 2 ^ 61) (hn : n < 2 ^ 35) :
    (DoublePipelineMode.KDF (family SHA256) order none ⟨bits secret, by bound⟩ ⟨[], bits seed, []⟩ (8 * n)
      (by simp [optionalLength]; omega)).map (·.toList) = some (bits (P_hash Fips180.SHA256.bytes secret seed n h)) := by
  have := P_hash_Msb SHA256 (max := 2 ^ 61) (by decide) (by decide) secret seed n h (by bound)
    (by simp [optionalLength]; omega) (by simp [ceilDiv]; omega)
  exact this

theorem TLS.P_SHA384 (secret seed : Bytes) (n : Nat)
    (h : secret.length < 2 ^ 125 ∧ 176 + seed.length < 2 ^ 125) (hn : n < 2 ^ 35) :
    (DoublePipelineMode.KDF (family SHA384) order none ⟨bits secret, by bound⟩ ⟨[], bits seed, []⟩ (8 * n)
      (by simp [optionalLength]; omega)).map (·.toList) = some (bits (P_hash Fips180.SHA384.bytes secret seed n h)) := by
  have := P_hash_Msb SHA384 (max := 2 ^ 125) (by decide) (by decide) secret seed n h (by bound)
    (by simp [optionalLength]; omega) (by simp [ceilDiv]; omega)
  exact this

theorem TLS.P_SHA512 (secret seed : Bytes) (n : Nat)
    (h : secret.length < 2 ^ 125 ∧ 192 + seed.length < 2 ^ 125) (hn : n < 2 ^ 35) :
    (DoublePipelineMode.KDF (family SHA512) order none ⟨bits secret, by bound⟩ ⟨[], bits seed, []⟩ (8 * n)
      (by simp [optionalLength]; omega)).map (·.toList) = some (bits (P_hash Fips180.SHA512.bytes secret seed n h)) := by
  have := P_hash_Msb SHA512 (max := 2 ^ 125) (by decide) (by decide) secret seed n h (by bound)
    (by simp [optionalLength]; omega) (by simp [ceilDiv]; omega)
  exact this

/-- The numbers of iterations in RFC 2246, 5, RFC 5246, 5, and RFC 2631, 2.1.3. -/
theorem iterations : ceilDiv 64 20 = 4 ∧ ceilDiv 80 16 = 5 ∧ ceilDiv 80 20 = 4 ∧ ceilDiv 80 32 = 3 ∧
    ceilDiv 24 20 = 2 ∧ ceilDiv 16 20 = 1 ∧ ceilDiv 5 20 = 1 := by decide

end Standards.Sp800135
