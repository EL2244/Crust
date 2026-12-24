import VrfRefine.Primitives.Statement
import Faest.Proof.CSEnc
/-! # The examples of FIPS 197, run in the kernel -/
namespace VrfRefine.Primitives
open Faest
theorem sbox_fast : sbox = fun b => sboxAffine (Enc.inv8 b) := funext fun b => by rw [sbox_affine, Enc.pow254]
theorem roundState_rec (k i : List B8) (r : ℕ) : roundState 4 k i r = Nat.rec (addBytes i (roundKey 4 k 0))
    (fun r s => addBytes (mixColumns 4 (shiftRows 0 4 (s.map sbox))) (roundKey 4 k (r + 1))) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [roundState, ih]; rfl
theorem aesVectors : AesVectors := by
  rw [AesVectors, aes_eq_encrypt (by decide), aes_eq_encrypt (by decide)]
  unfold encrypt keyExpansion subShift
  simp only [roundState_rec, sbox_fast]
  decide +kernel
end VrfRefine.Primitives
