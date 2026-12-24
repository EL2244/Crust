import Standards.Basic.Lemmas
import Standards.Basic.Lsb
import Wychelean.Utils.Bits

/-! Their bytes are `UInt8`, and their bit strings `BitVec n` or vectors. Their conversions are the library's. -/
namespace Agree
open Standards

variable {n m : Nat}

/-- Their byte strings, as ours. -/
def bytes (v : Vector UInt8 n) : Vector Byte n := v.map (·.toBitVec)

@[simp] theorem getElem_bytes (v : Vector UInt8 n) (i : Nat) (h : i < n) : (bytes v)[i] = v[i].toBitVec := by
  simp [bytes]

theorem bytes_inj {v w : Vector UInt8 n} : bytes v = bytes w ↔ v = w :=
  ⟨fun h => Vector.ext fun i hi => UInt8.toBitVec_inj.1 (by simpa using congrArg (·[i]) h), congrArg _⟩

/-- Every byte string of ours is one of theirs. -/
theorem exists_bytes (X : Vector Byte n) : ∃ v, bytes v = X := ⟨X.map UInt8.ofBitVec, by ext1; simp⟩

theorem bytes_append (v : Vector UInt8 n) (w : Vector UInt8 m) : bytes (v ++ w) = bytes v ++ bytes w :=
  Vector.map_append

theorem toBitsLE (x : BitVec n) : x.toBitsLE = bitsLsb x := by ext; simp [BitVec.toBitsLE, bitsLsb]

theorem ofBitsLE (X : Vector Bool n) : bitsLsb (.ofBitsLE X) = X := by rw [← toBitsLE, BitVec.toBitsLE_ofBitsLE]

theorem bytesToBits (v : Vector UInt8 n) : (Wychelean.bytesToBits v).toList = bitsOfBytesLsb (bytes v) :=
  List.ext_getElem (by simp) fun i h _ => by
    simp [getElem_bitsOfBytesLsb, Wychelean.bytesToBits, show i % 8 < 8 by omega]

theorem bitsToBytes (X : Vector Bool (8 * n)) : bytes (Wychelean.bitsToBytes X) = bytesOfBitsLsb X :=
  Vector.toList_inj.1 (bitsOfBytesLsb_inj (by
    rw [← bytesToBits, Wychelean.bytesToBits_bitsToBytes, bitsOfBytesLsb_bytesOfBitsLsb]))

theorem ofBytesLE (v : Vector UInt8 n) : (bitsLsb (.ofBytesLE v)).toList = bitsOfBytesLsb (bytes v) := by
  rw [← bytesToBits, Wychelean.bytesToBits_eq_toBitsLE, toBitsLE]

theorem toBytesLE (x : BitVec (8 * n)) : bytes x.toBytesLE = bytesOfBitsLsb (bitsLsb x) := by
  rw [← bitsToBytes, Wychelean.bitsToBytes_eq_toBytesLE, ← toBitsLE, BitVec.ofBitsLE_toBitsLE]

theorem ofBytesBE (v : Vector UInt8 n) : (bitsMsb (.ofBytesBE v)).toList = bitsOfBytesMsb (bytes v) :=
  List.ext_getElem (by simp) fun i h _ => by
    simp at h
    simp only [Vector.getElem_toList, getElem_bitsMsb, getElem_bitsOfBytesMsb, getElem_bytes,
      ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBytesBE v _ (show 8 * n - 1 - i < _ by omega),
      show n - 1 - (8 * n - 1 - i) / 8 = i / 8 by omega, show (8 * n - 1 - i) % 8 = 7 - i % 8 by omega]

theorem toBytesBE (x : BitVec (8 * n)) : bytes x.toBytesBE = bytesOfBitsMsb (bitsMsb x) :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj (by
    rw [← ofBytesBE, BitVec.ofBytesBE_toBytesBE, bitsOfBytesMsb_bytesOfBitsMsb]))

end Agree
