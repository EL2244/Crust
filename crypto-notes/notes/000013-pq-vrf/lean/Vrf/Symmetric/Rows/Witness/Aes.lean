import Vrf.Symmetric.Rows.Proof.AesRows
/-! # The AES rows: valid statements, dropped checks, and vectors -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Classical Vrf.Core Vole
variable {In : Type}

/-- Each key has a valid statement at each point. -/
theorem valid_exists (x : In) : (∀ k h, ∃ s : (aesSum In).St, s.h = h ∧ (aesSum In).Valid s k) ∧
    ∀ k h, ∃ s : (aesMode In).St, s.h = h ∧ (aesMode In).Valid s k :=
  ⟨fun k h => ⟨⟨(0, aes 128 k 0, aes 128 k (0 + one)), x, (aesSum In).fn k h, 0, h, ()⟩, rfl, ⟨rfl, rfl⟩, rfl⟩,
    fun k h => ⟨⟨(0, modeFn 4 k 0, modeFn 4 k 0), x, modeFn 6 k h, (0, 0), h, ()⟩, rfl, ⟨rfl, rfl⟩, rfl⟩⟩
/-- One check of a pair is not enough at zero, on either side. A hint is free at zero, and gives zero. -/
theorem one_half : (∀ v : Byte F2, half 0 v = 0) ∧ binv (0 : Byte F2) = 0 ∧ (∃ x : Byte F2, binv x ≠ 0) ∧
    ∀ h, hinted (0 : Byte F2) h = 0 := by
  have z : binv (0 : Byte F2) = 0 := by rw [← ofB_zero, binv_ofB, Faest.zero_pow254]
  have h0 (v : Byte F2) : half 0 v = 0 := by
    obtain ⟨b, rfl⟩ := ofB_surj v; rw [← ofB_zero, half_ofB]; exact congrArg ofB (by grind)
  refine ⟨h0, z, ⟨1, fun e => ?_⟩, fun h => (hinted_eq (h0 _)).trans z⟩
  exact one_ne_zero ((binv_binv 1).symm.trans ((congrArg binv e).trans z))
/-- Without the checks of the public key's two blocks, each key passes under each public key. -/
theorem without_blocks (s : (aesSum In).St) (k) (e : s.y = (aesSum In).fn k s.h) :
    ∃ w : Bits (Fin 1856), Zeros (keyChecks (wire w) (wire w) 128) ∧
      Zeros (sum (wire w) (wiredKeys (wire w) (wire w) 128) deep s.h.1 s.h.2 s.y 448) :=
  have h := (meets_sum (K := F2) _ _).1 (sum_exact.honest { s with pk := (s.pk.1, aes 128 k s.d, aes 128 k (s.d + one)) } k ⟨⟨rfl, rfl⟩, e⟩)
  ⟨_, h.1, h.2.1.1⟩
/-- Without the checks of the value's call, each value passes. -/
theorem without_value (s : (aesMode In).St) (k) (o : (aesMode In).opens s.pk s.d k) :
    ∃ w : Bits (Fin 1152), Zeros (mode (wire w) 4 deep s.d.1.1 s.d.1.2 s.pk.2.1 512) ∧
      Zeros (mode (wire w) 4 deep s.d.2.1 s.d.2.2 s.pk.2.2 832) :=
  have h := (meets_mode (K := F2) _ _).1 (mode_exact.honest { s with y := modeFn 6 k s.h } k ⟨o, rfl⟩)
  ⟨_, h.1.2, h.2⟩
theorem toVec_ofVec {n} (x : BitVec n) : toVec (ofVec x) = x := ofVec_inj (ofVec_toVec _)
open Faest in
theorem sbox_fast : sbox = fun b => sboxAffine (Enc.inv8 b) := funext fun b => by rw [sbox_affine, Enc.pow254]
open Faest in
theorem roundState_rec (k i : List B8) (r : ℕ) : roundState 4 k i r = Nat.rec (addBytes i (roundKey 4 k 0))
    (fun r s => addBytes (mixColumns 4 (shiftRows 0 4 (s.map sbox))) (roundKey 4 k (r + 1))) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [roundState, ih]; rfl
/-- FIPS 197, appendix C.1 and C.2. The first byte is the lowest. -/
theorem vectors :
    aes 128 (ofVec 0x0f0e0d0c0b0a09080706050403020100) (ofVec 0xffeeddccbbaa99887766554433221100) =
      ofVec 0x5ac5b47080b7cdd830047b6ad8e0c469 ∧
    aes 192 (ofVec 0x17161514131211100f0e0d0c0b0a09080706050403020100) (ofVec 0xffeeddccbbaa99887766554433221100) =
      ofVec 0x91710deca070af6ee0df4c86a47ca9dd := by
  simp only [aes, toVec_ofVec, ofVec_inj.eq_iff]
  rw [Faest.aes_eq_encrypt (by decide), Faest.aes_eq_encrypt (by decide)]
  unfold Faest.encrypt Faest.keyExpansion Faest.subShift
  simp only [roundState_rec, sbox_fast]
  decide +kernel
end Vrf.Symmetric.Rows.Aes
