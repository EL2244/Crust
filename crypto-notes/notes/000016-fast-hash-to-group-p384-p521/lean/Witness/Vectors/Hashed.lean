import Witness.Vectors
import Standards.Fips202.Fast
import Theorems.Basic

namespace HashToGroup.Vectors
open Standards Sp800186
open Rfc8032 (ascii SHAKE256)

/-- The inputs labelled SHAKE256("…") are these outputs. -/
theorem hashed : ∀ row ∈ hashed384 ++ hashed521, (SHAKE256 (ascii row.1) row.2.1).toList = string row.2 := by
  have bits (x S : Bytes) (n) (h : (Fips202.Fast.KECCAK 512 (bitsOfBytesLsb x ++ [1, 1, 1, 1]) (8 * n) (by omega)).toList =
      bitsOfBytesLsb S) : (SHAKE256 x n).toList = S :=
    bitsOfBytesLsb_injective (by rw [SHAKE256, bitsOfBytesLsb_bytesOfBitsLsb, Fips202.SHAKE256, Fips202.Fast.KECCAK_eq, h])
  simp only [hashed384, hashed521, List.cons_append, List.nil_append, List.forall_mem_cons]
  and_intros <;> first | apply bits; decide +kernel | nofun

end HashToGroup.Vectors
