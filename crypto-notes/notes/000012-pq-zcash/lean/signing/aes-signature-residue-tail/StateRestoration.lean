import ByteFormatInstance
/-! The coefficients of a gate in the byte format. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

theorem fmt_n (ep ce : LL) (v : B) :
    ep * (eL (linInv v ^ 128) + wL * eL (linInv v ^ 2)) + ce * (wL * eL (linInv v)) =
      ∑ i : Fin 8, (ep * (eL (la (i + 1) ^ 128) + wL * eL (la (i - 1) ^ 2)) + ce * wL * eL (la i)) * eL v ^ 2 ^ i.1 := by
  have h : ∀ v : B, sqn 7 (∑ j : Fin 8, la j * sqn j v) = ∑ i : Fin 8, sqn 7 (la (i + 1)) * sqn i v ∧
      sqn 1 (∑ j : Fin 8, la j * sqn j v) = ∑ i : Fin 8, sqn 1 (la (i - 1)) * sqn i v := by decide +kernel
  simp only [sqn_eq, pow_one, show 2 ^ 7 = 128 from rfl] at h
  rw [linInv, (h v).1, (h v).2]
  simp only [map_sum, map_mul, map_pow eL v, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
end AesProofSig
#print axioms AesProofSig.fmt_n
