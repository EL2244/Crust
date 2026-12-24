import Standards.Rfc9858
import Theorems.Fips202.Sponge
import Theorems.Rfc8554

namespace Standards.Rfc9858
open Rfc8554 Fips180

theorem SHA256_192_abc : natOfBytesBE (SHA256.bytes [0x61, 0x62, 0x63] (by decide)) =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad ∧ natOfBytesBE (SHA256_192 [0x61, 0x62, 0x63]) =
    0xba7816bf8f01cfea414140de5dae2223b00361a396177a9c := by
  decide +kernel

/-- SHA-256/192 is the leftmost 192 bits of SHA-256 (FIPS 180-4, section 7). -/
theorem SHA256_192_eq (M : Bytes) (h h') :
    bitsOfBytesMsb (SHA256_192 M h) = (SHA256 (bitsOfBytesMsb M) h').toList.take 192 := by
  rw [← bitsOfBytesMsb_bytesOfBitsMsb (n := 32), ← bitsOfBytesMsb_take _ 24]
  exact congrArg bitsOfBytesMsb (toList_first 24 _ (by simp))

/-- SHAKE256/256 and SHAKE256/192 are the first bits of every longer output of SHAKE256. -/
theorem SHAKE256_eq (max h₁ h₂) (M : Bytes) (h) (d : Nat) :
    bitsOfBytesLsb ((SHAKE256_256 max h₁).hash M h) =
      (Fips202.SHAKE256 (bitsOfBytesLsb M) (256 + d)).toList.take 256 ∧
    bitsOfBytesLsb ((SHAKE256_192 max h₂).hash M h) =
      (Fips202.SHAKE256 (bitsOfBytesLsb M) (192 + d)).toList.take 192 := by
  constructor <;> rw [bitsOfBytesLsb_bytesOfBitsLsb] <;>
    exact (congrArg Vector.toList (Fips202.SHAKE_prefix _ _ d).2).symm

/-- Each row is found by its typecode, so that the theorems on RFC 8554 hold for every choice of rows. -/
theorem registered {P O} (hP : P ∈ table2) (hO : O ∈ table1) : HSS.Level.Registered table1 table2 ⟨P, O⟩ :=
  ⟨find?_of_nodup (·.type) (by decide) hO, find?_of_nodup (·.type) (by decide) hP⟩

/-- 9: the identifiers come from the ranges that RFC 8554 leaves unassigned. -/
theorem unassigned : (∀ P ∈ Table1, LMOTS.Unassigned P.type) ∧ ∀ P ∈ Table2, LMS.Unassigned P.type := by
  unfold LMOTS.Unassigned LMS.Unassigned; decide

/-- The heights and Winternitz parameters of Table 3, for a hash function given by its rows. -/
def sizes (W4 W8 : LMOTS.ParameterSet) (H10 H15 H20 : LMS.ParameterSet) : List Nat :=
  [(H15, []), (H20, []), (H15, [H10]), (H15, [H15]), (H20, [H10]), (H20, [H15])].flatMap fun (top, lower) =>
    [SigSize W4 top lower, SigSize W8 top lower]

open LMOTS LMS in
theorem Table3 :
    let long := [2672, 1616, 2832, 1776, 5236, 3124, 5396, 3284, 5396, 3284, 5556, 3444]
    let short := [1624, 1024, 1744, 1144, 3172, 1972, 3292, 2092, 3292, 2092, 3412, 2212]
    sizes LMOTS_SHA256_N32_W4 LMOTS_SHA256_N32_W8 LMS_SHA256_M32_H10 LMS_SHA256_M32_H15 LMS_SHA256_M32_H20 = long ∧
    sizes LMOTS_SHAKE_N32_W4 LMOTS_SHAKE_N32_W8 LMS_SHAKE_M32_H10 LMS_SHAKE_M32_H15 LMS_SHAKE_M32_H20 = long ∧
    sizes LMOTS_SHA256_N24_W4 LMOTS_SHA256_N24_W8 LMS_SHA256_M24_H10 LMS_SHA256_M24_H15 LMS_SHA256_M24_H20 = short ∧
    sizes LMOTS_SHAKE_N24_W4 LMOTS_SHAKE_N24_W8 LMS_SHAKE_M24_H10 LMS_SHAKE_M24_H15 LMS_SHAKE_M24_H20 = short ∧
    ∀ x ∈ long.zip short, 60 * x.1 ≤ 100 * x.2 ∧ 100 * x.2 ≤ 65 * x.1 := by
  decide

end Standards.Rfc9858
