import Agree.Sp80038b
import Standards.Rfc4493.Lemmas

/-! RFC 4493. Both sides work on bytes. The outside specification is that of SP 800-38B, with AES-128. -/
namespace Agree.Rfc4493
open Standards Standards.Rfc4493 Agree.Sp80038a
open VG.Spec
variable {n : Nat}

private theorem same (x : Vector Byte n) : Same x.toList (bits x) := (toList_bits x).symm

private theorem eq {x : Bytes} {y : Vector Byte n} (e : Same x (bits y)) : x = y.toList :=
  bitsOfBytesMsb_inj (e.trans (toList_bits y))

/-- Every string. -/
theorem shiftLeft1 (x : Vector Byte n) : Cmac.shiftLeft1 x.toList = (shiftLeft x).toList :=
  eq (bits_shiftLeft x ▸ Sp80038b.shiftLeft1 (same x))

/-- Every string but the empty one. -/
theorem msb1 (x : Vector Byte n) (h) : Cmac.msb1 x.toList = Rfc4493.MSB x h := by
  have := congrArg (·[0]) (Sp80038b.msb1 (same x) (by simp; omega))
  simpa [Rfc4493.MSB, bits] using this

theorem constants : Cmac.zeros 16 = const_Zero.toList ∧ Cmac.rb 16 = const_Rb.toList := by decide +kernel

variable (K : Vector Byte 16)

private theorem ciph : SameFunction (Cmac.aes K.toList) (CIPH K) := (aes (Nk := 4) K).1

/-- Every key and block. -/
theorem aes (M : Vector Byte 16) : Cmac.aes K.toList M.toList = (AES_128 K M).toList :=
  eq (bits_AES_128 K M ▸ ciph K (same M))

/-- Every key. -/
theorem subkeys :
    Cmac.subkeys (Cmac.aes K.toList) 16 = ((Generate_Subkey K).1.toList, (Generate_Subkey K).2.toList) := by
  have := Sp80038b.subkeys (k := 16) (ciph K)
  rw [← Generate_Subkey_eq] at this
  rw [← eq this.1, ← eq this.2]

/-- Every string of fewer than 16 bytes. -/
theorem padding (x : Bytes) (h) : x ++ [0x80] ++ Cmac.zeros (16 - x.length - 1) = (padding x h).toList := by
  refine bitsOfBytesMsb_inj ?_
  rw [Standards.Rfc4493.padding, bitsOfBytesMsb_bytesOfBitsMsb]
  exact Sp80038b.padding (k := 16) (List.take_of_length_le (by simp)).symm (by omega)

variable {len : Nat} (M : Vector Byte len)

/-- Every key and message. -/
theorem aesCmac : Cmac.aesCmac K.toList 16 M.toList = (AES_CMAC K M).toList :=
  eq (AES_CMAC_eq K M ▸ Sp80038b.mac (k := 16) (ciph K) M.toList 16 _)

/-- A MAC truncated to whole bytes. -/
theorem truncate (t : Nat) (h) :
    bitsOfBytesMsb (Cmac.aesCmac K.toList t M.toList) = (truncate (8 * t) (AES_CMAC K M) h).toList :=
  truncate_eq K M _ h ▸ Sp80038b.mac (k := 16) (ciph K) M.toList t h

/-- The outside specification leaves verification to its caller. `Verify_MAC` is the comparison with its MAC. -/
theorem verify (T' : Bytes) : Verify_MAC K M T' ↔ Cmac.aesCmac K.toList 16 M.toList = T' := by
  simp [aesCmac, Verify_MAC]

end Agree.Rfc4493
