import Agree.Fips198
import Agree.Rfc8018
import Standards.Sp800132.Lemmas

/-! SP 800-132. The outside specification is PBKDF2 of RFC 8018, on salts and keys of whole bytes. A key of `kLen` bits
is the start of its key of `⌈kLen / 8⌉` bytes. For `C = 0` the steps of the text give zeros, and the outside function
gives the key for `C = 1`. -/
namespace Agree.Sp800132
open Standards Standards.Sp800132 Standards.Fips180 VG.Spec
open Standards.Fips198 (HashFunction HMAC)
open Agree.Sp80038a (Same SameSequence)
variable {B L : Nat}

/-- Every `i < 2^32`. -/
theorem int (i h) : Same (Pbkdf2.int i) (Int i h) := by
  rw [Same, Rfc8018.int i h]; exact bitsOfBytesMsb_bytesBE _

/-- `prf` is HMAC over `H` with the key `P`, on whole bytes. -/
abbrev Keyed (prf : Bytes → Bytes) (H : HashFunction B L) (P : Bits) : Prop :=
  ∀ X hK h, Same (prf X) (HMAC bitsMsb (@H) P (bitsOfBytesMsb X) hK h)

section
variable {prf : Bytes → Bytes} {H : HashFunction B L} {P : Bits} (keyed : Keyed prf (@H) P) (S : Bytes) (C kLen : Nat)
  (pos : 0 < C)
include keyed pos

/-- Every positive `C`. -/
theorem T (i h) : Same (Pbkdf2.F prf S C i) (T (@H) P (bitsOfBytesMsb S) C i h) := by
  have next {u j} (e : bitsOfBytesMsb u = U (@H) P _ i h j) :
      Same (prf u) (HMAC bitsMsb (@H) P (U (@H) P _ i h j) h.1.1 ⟨(U (@H) P _ i h j).2, h.1.2.2⟩) := by
    simp only [← e]; exact keyed ..
  have loop (k j : Nat) {u t} (eu : bitsOfBytesMsb u = U (@H) P _ i h j)
      (et : Same t (Standards.Sp800132.T (@H) P _ j i h)) :
      Same (Pbkdf2.iterate prf k u t) (Standards.Sp800132.T (@H) P _ (j + k) i h) := by
    induction k generalizing j u t with
    | zero => exact et
    | succ k ih =>
      rw [show j + (k + 1) = j + 1 + k by omega]
      exact ih _ (next eu) (T_succ .. ▸ Sp80038a.xor et (next eu))
  have first := next (u := S ++ Pbkdf2.int i) (j := 0) (by rw [bitsOfBytesMsb_append, int i h.2]; rfl)
  have := loop (C - 1) 1 first (first.trans (congrArg _ (by rw [T_succ, T_zero]; ext; simp)))
  rwa [show 1 + (C - 1) = C by omega] at this

/-- Every positive `C`, every password, every salt of whole bytes and every `kLen` that the text admits, with the
error indicator. -/
theorem PBKDF [NeZero (8 * L)] (hk h) :
    (Pbkdf2.pbkdf2 prf L S C (ceilDiv kLen 8)).map (fun x => (bitsOfBytesMsb x).take kLen) =
      (PBKDF (@H) C P (bitsOfBytesMsb S) kLen hk h).map (·.toList) := by
  have some := isSome_PBKDF (@H) P _ C kLen hk h
  have long : (2 ^ 32 - 1) * L < ceilDiv kLen 8 ↔ ¬kLen ≤ (2 ^ 32 - 1) * (8 * L) := by unfold ceilDiv; omega
  cases e : Standards.Sp800132.PBKDF .. <;> simp [e] at some
  · rw [Pbkdf2.pbkdf2, if_yes (by omega)]; rfl
  have := NeZero.ne (8 * L)
  have := le_ceilDiv_mul kLen 8
  have : NeZero L := ⟨by omega⟩
  have := le_ceilDiv_mul (ceilDiv kLen 8) L
  have : ceilDiv (ceilDiv kLen 8) L ≤ 2 ^ 32 - 1 := ceilDiv_le (by omega)
  simp only [Pbkdf2.pbkdf2, if_no (show ¬(2 ^ 32 - 1) * L < ceilDiv kLen 8 by omega), Option.map_some, Option.some.injEq,
    show (ceilDiv kLen 8 + L - 1) / L = ceilDiv (ceilDiv kLen 8) L from congrArg (· / _) (by omega)]
  rw [bitsOfBytesMsb_take, List.take_take, Nat.min_eq_left (by omega), List.flatMap_def, SameSequence.flatten
    (X := .ofFn fun k : Fin (ceilDiv (ceilDiv kLen 8) L) => Standards.Sp800132.T (@H) P _ C (k + 1) ⟨h, by omega⟩)
    (.ext (by simp) fun k _ _ => by simpa using T keyed S C pos _ _)]
  refine List.ext_getElem (by simp [Nat.mul_left_comm _ 8]; omega) fun k _ hk => ?_
  have hk : k < kLen := by simpa using hk
  have : k / (8 * L) < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  simp [getElem_PBKDF (@H) P _ C kLen e k hk ⟨h, by omega⟩]

end

variable (P S : Bytes)

/-- The functions of FIPS 180-4, with every password of whole bytes. -/
theorem keyed :
    Keyed (B := 64) (L := 20) (Hmac.hmac Hmac.sha1 P) (@SHA1) (bitsOfBytesMsb P) ∧
    Keyed (B := 64) (L := 28) (Hmac.hmac Hmac.sha224 P) (@SHA224) (bitsOfBytesMsb P) ∧
    Keyed (B := 64) (L := 32) (Hmac.hmac Hmac.sha256 P) (@SHA256) (bitsOfBytesMsb P) ∧
    Keyed (B := 128) (L := 48) (Hmac.hmac Hmac.sha384 P) (@SHA384) (bitsOfBytesMsb P) ∧
    Keyed (B := 128) (L := 64) (Hmac.hmac Hmac.sha512 P) (@SHA512) (bitsOfBytesMsb P) ∧
    Keyed (B := 128) (L := 28) (Hmac.hmac Hmac.sha512_224 P) (@SHA512_224) (bitsOfBytesMsb P) ∧
    Keyed (B := 128) (L := 32) (Hmac.hmac Hmac.sha512_256 P) (@SHA512_256) (bitsOfBytesMsb P) :=
  open Agree.Fips198 in
  ⟨hmac_sha1 P, hmac_sha224 P, hmac_sha256 P, hmac_sha384 P, hmac_sha512 P, hmac_sha512_224 P, hmac_sha512_256 P⟩

/-- Every positive `C`, and every password and salt of whole bytes and `kLen` that the text admits. -/
theorem pbkdf2HmacSha256 (C kLen : Nat) (pos : 0 < C) (hk h) :
    (Pbkdf2.pbkdf2HmacSha256 P S C (ceilDiv kLen 8)).map (fun x => (bitsOfBytesMsb x).take kLen) =
      (Standards.Sp800132.PBKDF (B := 64) (L := 32) (@SHA256) C (bitsOfBytesMsb P) (bitsOfBytesMsb S) kLen hk h).map
        (·.toList) :=
  PBKDF (keyed P).2.2.1 S C kLen pos hk h

end Agree.Sp800132
