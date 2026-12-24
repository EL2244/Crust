import Standards.Fips202.Fast
import Standards.Rfc8554Second

/-!
# RFC 9858, Additional Parameter Sets for HSS/LMS Hash-Based Signatures (October 2025), second text

SHAKE256 takes messages of any length, so its rows are given for every limit `max` from that of SHA-256 upwards.
-/
namespace Standards.Rfc9858Second
open Rfc8554Second

/-! ## 2 Additional hash function definitions -/

/-- 2.1. -/
def SHA256_192 (M : Bytes) (h : M.length < 2 ^ 61 := by bound) : Vector Byte 24 :=
  first 24 (Fips180.SHA256.bytes M h) (by simp)

/-- 2.2. -/
def SHAKE256_256 (M : Bytes) : Vector Byte 32 := bytesOfBitsLsb (n := 32) (Fips202.SHAKE256 (bitsOfBytesLsb M) 256)

/-- 2.3. -/
def SHAKE256_192 (M : Bytes) : Vector Byte 24 := bytesOfBitsLsb (n := 24) (Fips202.SHAKE256 (bitsOfBytesLsb M) 192)

/-- 2: a limit on the length of messages, in bytes. -/
class Limit (max : Nat) : Prop where
  le : 2 ^ 61 ≤ max

instance : Limit (2 ^ 61) := ⟨by decide⟩

variable (max : Nat) [Limit max]

/-- Proves the sizes of a row that has the limit `max`. -/
local macro "limit" : tactic => `(tactic| (have := Limit.le (max := max); simp; first | omega | exact ⟨by omega, by decide⟩))

/-- 2: the three functions with their sizes. -/
abbrev SHA256_192.bytes : Hash := ⟨64, 24, 2 ^ 61, @SHA256_192, by decide⟩
abbrev SHAKE256_256.bytes : Hash := ⟨136, 32, max, fun M _ => SHAKE256_256 M, by limit⟩
abbrev SHAKE256_192.bytes : Hash := ⟨136, 24, max, fun M _ => SHAKE256_192 M, by limit⟩

/-! ## 3 Additional LM-OTS parameter sets -/

/-- Table 1. -/
abbrev LMOTS_SHA256_N24_W1 : LMOTS.Params :=
  { hash := SHA256_192.bytes, n := 24, w := 1, p := 200, ls := 8, type := 0x05 }
abbrev LMOTS_SHA256_N24_W2 : LMOTS.Params :=
  { hash := SHA256_192.bytes, n := 24, w := 2, p := 101, ls := 6, type := 0x06 }
abbrev LMOTS_SHA256_N24_W4 : LMOTS.Params :=
  { hash := SHA256_192.bytes, n := 24, w := 4, p := 51, ls := 4, type := 0x07 }
abbrev LMOTS_SHA256_N24_W8 : LMOTS.Params :=
  { hash := SHA256_192.bytes, n := 24, w := 8, p := 26, ls := 0, type := 0x08 }
abbrev LMOTS_SHAKE_N32_W1 : LMOTS.Params :=
  { hash := SHAKE256_256.bytes max, n := 32, w := 1, p := 265, ls := 7, type := 0x09, range := by limit }
abbrev LMOTS_SHAKE_N32_W2 : LMOTS.Params :=
  { hash := SHAKE256_256.bytes max, n := 32, w := 2, p := 133, ls := 6, type := 0x0A, range := by limit }
abbrev LMOTS_SHAKE_N32_W4 : LMOTS.Params :=
  { hash := SHAKE256_256.bytes max, n := 32, w := 4, p := 67, ls := 4, type := 0x0B, range := by limit }
abbrev LMOTS_SHAKE_N32_W8 : LMOTS.Params :=
  { hash := SHAKE256_256.bytes max, n := 32, w := 8, p := 34, ls := 0, type := 0x0C, range := by limit }
abbrev LMOTS_SHAKE_N24_W1 : LMOTS.Params :=
  { hash := SHAKE256_192.bytes max, n := 24, w := 1, p := 200, ls := 8, type := 0x0D, range := by limit }
abbrev LMOTS_SHAKE_N24_W2 : LMOTS.Params :=
  { hash := SHAKE256_192.bytes max, n := 24, w := 2, p := 101, ls := 6, type := 0x0E, range := by limit }
abbrev LMOTS_SHAKE_N24_W4 : LMOTS.Params :=
  { hash := SHAKE256_192.bytes max, n := 24, w := 4, p := 51, ls := 4, type := 0x0F, range := by limit }
abbrev LMOTS_SHAKE_N24_W8 : LMOTS.Params :=
  { hash := SHAKE256_192.bytes max, n := 24, w := 8, p := 26, ls := 0, type := 0x10, range := by limit }

def Table1 : List LMOTS.Params := [
  LMOTS_SHA256_N24_W1, LMOTS_SHA256_N24_W2, LMOTS_SHA256_N24_W4, LMOTS_SHA256_N24_W8,
  LMOTS_SHAKE_N32_W1 max, LMOTS_SHAKE_N32_W2 max, LMOTS_SHAKE_N32_W4 max, LMOTS_SHAKE_N32_W8 max,
  LMOTS_SHAKE_N24_W1 max, LMOTS_SHAKE_N24_W2 max, LMOTS_SHAKE_N24_W4 max, LMOTS_SHAKE_N24_W8 max]

/-- 3: Table 1 of RFC 8554 with these additions. -/
def lmotsTable : List LMOTS.Params := LMOTS.Table1 ++ Table1 max

/-! ## 4 Additional LMS parameter sets -/

/-- Table 2. -/
abbrev LMS_SHA256_M24_H5 : LMS.Params :=
  { hash := SHA256_192.bytes, m := 24, h := 5, type := 0x0A }
abbrev LMS_SHA256_M24_H10 : LMS.Params :=
  { hash := SHA256_192.bytes, m := 24, h := 10, type := 0x0B }
abbrev LMS_SHA256_M24_H15 : LMS.Params :=
  { hash := SHA256_192.bytes, m := 24, h := 15, type := 0x0C }
abbrev LMS_SHA256_M24_H20 : LMS.Params :=
  { hash := SHA256_192.bytes, m := 24, h := 20, type := 0x0D }
abbrev LMS_SHA256_M24_H25 : LMS.Params :=
  { hash := SHA256_192.bytes, m := 24, h := 25, type := 0x0E }
abbrev LMS_SHAKE_M32_H5 : LMS.Params :=
  { hash := SHAKE256_256.bytes max, m := 32, h := 5, type := 0x0F, range := by limit }
abbrev LMS_SHAKE_M32_H10 : LMS.Params :=
  { hash := SHAKE256_256.bytes max, m := 32, h := 10, type := 0x10, range := by limit }
abbrev LMS_SHAKE_M32_H15 : LMS.Params :=
  { hash := SHAKE256_256.bytes max, m := 32, h := 15, type := 0x11, range := by limit }
abbrev LMS_SHAKE_M32_H20 : LMS.Params :=
  { hash := SHAKE256_256.bytes max, m := 32, h := 20, type := 0x12, range := by limit }
abbrev LMS_SHAKE_M32_H25 : LMS.Params :=
  { hash := SHAKE256_256.bytes max, m := 32, h := 25, type := 0x13, range := by limit }
abbrev LMS_SHAKE_M24_H5 : LMS.Params :=
  { hash := SHAKE256_192.bytes max, m := 24, h := 5, type := 0x14, range := by limit }
abbrev LMS_SHAKE_M24_H10 : LMS.Params :=
  { hash := SHAKE256_192.bytes max, m := 24, h := 10, type := 0x15, range := by limit }
abbrev LMS_SHAKE_M24_H15 : LMS.Params :=
  { hash := SHAKE256_192.bytes max, m := 24, h := 15, type := 0x16, range := by limit }
abbrev LMS_SHAKE_M24_H20 : LMS.Params :=
  { hash := SHAKE256_192.bytes max, m := 24, h := 20, type := 0x17, range := by limit }
abbrev LMS_SHAKE_M24_H25 : LMS.Params :=
  { hash := SHAKE256_192.bytes max, m := 24, h := 25, type := 0x18, range := by limit }

def Table2 : List LMS.Params := [
  LMS_SHA256_M24_H5, LMS_SHA256_M24_H10, LMS_SHA256_M24_H15, LMS_SHA256_M24_H20, LMS_SHA256_M24_H25,
  LMS_SHAKE_M32_H5 max, LMS_SHAKE_M32_H10 max, LMS_SHAKE_M32_H15 max, LMS_SHAKE_M32_H20 max, LMS_SHAKE_M32_H25 max,
  LMS_SHAKE_M24_H5 max, LMS_SHAKE_M24_H10 max, LMS_SHAKE_M24_H15 max, LMS_SHAKE_M24_H20 max, LMS_SHAKE_M24_H25 max]

/-- 4: Table 2 of RFC 8554 with these additions. -/
def lmsTable : List LMS.Params := LMS.Table2 ++ Table2 max

/-! ## 5 Usage within HSS -/

/-- 5: verification with both sets of tables. Keys and signatures are made by the algorithms of RFC 8554 from the rows
above. -/
def verify (pub message S : Bytes) : Bool := HSS.verify (lmotsTable max) (lmsTable max) pub message S

end Standards.Rfc9858Second
