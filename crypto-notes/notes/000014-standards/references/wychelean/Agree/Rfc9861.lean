import Agree.Fips202.Stream
import Theorems.Rfc9861.TurboSHAKE
import Wychelean.Hashes.TurboSHAKE.XOF.Basic

/-! RFC 9861, section 2. The outside specification works on bits, over its sponge of FIPS 202. -/
namespace Agree.Rfc9861
open Standards Standards.Rfc9861 Agree.Fips202
open Standards.Fips202 (KECCAK_p SPONGE pad10s1)
open Wychelean.Hashes.TurboSHAKE Wychelean.Hashes.SHA3.Incremental

variable {n t : Nat} {B : Bytes}

theorem KP_bits (S : BitVec 1600) : bitsLsb (Internal.KP S) = KECCAK_p 1600 12 (bitsLsb S) := keccak_p .w1600 12 S

/-- 2.2, on every state of 200 bytes. -/
theorem KP (S : Vector UInt8 200) :
    bytes (BitVec.toBytesLE (n := 200) (Internal.KP (.ofBytesLE S))) = KP (bytes S) := by
  rw [toBytesLE, KP_bits, Standards.Rfc9861.KP]
  refine congrArg (fun X => bytesOfBitsLsb (n := 200) (KECCAK_p 1600 12 X)) (Vector.toList_inj.1 ?_)
  rw [toList_first, List.take_of_length_le (by simp), ← ofBytesLE]

/-- 2.1: the two ranges of the domain separation byte are the same. -/
theorem separator (D : UInt8) : 0 < D ∧ D < 0x80 ↔ IsSeparator D.toBitVec := by
  simp [IsSeparator, UInt8.lt_iff_toNat_lt, BitVec.le_def]; omega

theorem domainSuffix (D : UInt8) : (bitsLsb (Internal.domainSuffix D)).toList = suffix D.toBitVec := by
  have : D.toNat.log2 ≤ 8 := by
    by_cases h : D.toNat = 0
    · simp [h]
    · exact Nat.le_of_lt ((Nat.log2_lt h).2 D.toNat_lt)
  exact List.ext_getElem (by simp [suffix, this]) fun i _ _ => by
    simp [suffix, Internal.domainSuffix, ← BitVec.getLsbD_eq_getElem]; simp_all

/-- 2.2, for every rate of whole bytes, message, separator and length of output. -/
theorem turboShake (r) (hr : 0 < r ∧ r < 200) (M : Vector UInt8 n) (D : UInt8) (L) (hD : IsSeparator D.toBitVec) :
    bytes (Internal.turboShake (1600 - 8 * r) M D L) = TurboSHAKE r (bytes M) D.toBitVec L hr := by
  have : 1600 - (1600 - 8 * r) = 8 * r := by omega
  rw [TurboSHAKE_eq_SPONGE _ _ _ _ _ hD, Internal.turboShake, toBytesLE, sponge KP_bits, bitsLsb_append, ofBytesLE,
    domainSuffix]
  simp only [this]

/-- 2.2, for every message, separator and length of output. -/
theorem turboShake128 (M : Vector UInt8 n) (D L hD) :
    bytes (turboShake128 M D L hD) = TurboSHAKE128 (bytes M) D.toBitVec L ((separator D).1 hD) :=
  turboShake 168 _ M D L ((separator D).1 hD)

/-- 2.2, for every message, separator and length of output. -/
theorem turboShake256 (M : Vector UInt8 n) (D L hD) :
    bytes (turboShake256 M D L hD) = TurboSHAKE256 (bytes M) D.toBitVec L ((separator D).1 hD) :=
  turboShake 136 _ M D L ((separator D).1 hD)

/-! ## Their incremental interface -/

/-- Their state has absorbed the bytes `B`, and after that taken `D` and given out `t` bytes. -/
abbrev AbsorbedBytes (c : Nat) (B : Bytes) (s : sponge.absorbingState (1600 - c)) :=
  Absorbed (KECCAK_p 1600 12) (bitsOfBytesLsb B) s
abbrev SqueezedBytes (c : Nat) (B : Bytes) (D : Byte) (t : Nat) (s : sponge.squeezingState (1600 - c)) :=
  Squeezed (KECCAK_p 1600 12) (bitsOfBytesLsb B ++ suffix D) (8 * t) s

theorem init128 : AbsorbedBytes 256 [] TurboSHAKE128.init := Fips202.init _
theorem absorb128 {s} (h : AbsorbedBytes 256 B s) (M : Vector UInt8 n) :
    AbsorbedBytes 256 (B ++ bytes M) (TurboSHAKE128.absorb s M) := by
  rw [AbsorbedBytes, bitsOfBytesLsb_append, ← bytesToBits]; exact Fips202.absorb _ KP_bits h _
theorem finalize128 {s} (h : AbsorbedBytes 256 B s) (D hD) :
    SqueezedBytes 256 B D.toBitVec 0 (TurboSHAKE128.finalize s D hD) := by
  rw [SqueezedBytes, ← domainSuffix, ← toBitsLE]; exact Fips202.finalize _ KP_bits h _
theorem squeeze128 {D s} (h : SqueezedBytes 256 B D t s) (hD) (L : Nat) :
    SqueezedBytes 256 B D (t + L) (TurboSHAKE128.squeeze s L).1 ∧ (bytes (TurboSHAKE128.squeeze s L).2).toList =
      (TurboSHAKE128 B D (t + L) hD).toList.drop t := by
  rw [TurboSHAKE128_eq_SPONGE]; exact squeezeBytes _ KP_bits h L

/-- 2.1 and 2.2: for all byte strings absorbed, separators and lengths squeezed. -/
theorem stream128 (Ms : List (Array UInt8)) (D hD) (Ls : List Nat) :
    (squeezes TurboSHAKE128.squeeze (TurboSHAKE128.finalize
      (Ms.foldl (TurboSHAKE128.absorb · ·.toVector) TurboSHAKE128.init) D hD) Ls).map (·.toBitVec) =
    (TurboSHAKE128 (Ms.flatMap fun M => bytes M.toVector) D.toBitVec Ls.sum
      ((separator D).1 hD)).toList := by
  rw [TurboSHAKE128_eq_SPONGE, ← domainSuffix, ← toBitsLE]; exact streamBytes _ KP_bits Ms _ Ls

theorem init256 : AbsorbedBytes 512 [] TurboSHAKE256.init := Fips202.init _
theorem absorb256 {s} (h : AbsorbedBytes 512 B s) (M : Vector UInt8 n) :
    AbsorbedBytes 512 (B ++ bytes M) (TurboSHAKE256.absorb s M) := by
  rw [AbsorbedBytes, bitsOfBytesLsb_append, ← bytesToBits]; exact Fips202.absorb _ KP_bits h _
theorem finalize256 {s} (h : AbsorbedBytes 512 B s) (D hD) :
    SqueezedBytes 512 B D.toBitVec 0 (TurboSHAKE256.finalize s D hD) := by
  rw [SqueezedBytes, ← domainSuffix, ← toBitsLE]; exact Fips202.finalize _ KP_bits h _
theorem squeeze256 {D s} (h : SqueezedBytes 512 B D t s) (hD) (L : Nat) :
    SqueezedBytes 512 B D (t + L) (TurboSHAKE256.squeeze s L).1 ∧ (bytes (TurboSHAKE256.squeeze s L).2).toList =
      (TurboSHAKE256 B D (t + L) hD).toList.drop t := by
  rw [TurboSHAKE256_eq_SPONGE]; exact squeezeBytes _ KP_bits h L

/-- 2.1 and 2.2: for all byte strings absorbed, separators and lengths squeezed. -/
theorem stream256 (Ms : List (Array UInt8)) (D hD) (Ls : List Nat) :
    (squeezes TurboSHAKE256.squeeze (TurboSHAKE256.finalize
      (Ms.foldl (TurboSHAKE256.absorb · ·.toVector) TurboSHAKE256.init) D hD) Ls).map (·.toBitVec) =
    (TurboSHAKE256 (Ms.flatMap fun M => bytes M.toVector) D.toBitVec Ls.sum
      ((separator D).1 hD)).toList := by
  rw [TurboSHAKE256_eq_SPONGE, ← domainSuffix, ← toBitsLE]; exact streamBytes _ KP_bits Ms _ Ls

end Agree.Rfc9861
