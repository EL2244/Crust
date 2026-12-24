import SailArm.LanesBase
import Isa.A64.Forms.Crypto
/-! # eor3, bcax, rax1, xar -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem simdOn_spec (h : Cfg σ) : AArch64_CheckFPAdvSIMDEnabled () σ = .ok () σ := WP.eq (by
  have a := h.fp1; have b := h.fp2
  cases e : inHost σ <;> cases e1 : feat σ .FEAT_VHE <;> cases e2 : _get_HCR_EL2_Type_E2H (get σ HCR_EL2) == 1#1 <;> simp [e, e1, e2] at a b <;>
  sail_run! [h.el, h.sm, h.fp3, *] <;> sail_rfl)
theorem slice_xor (x y : BitVec n) : (x ^^^ y).extractLsb' lo k = x.extractLsb' lo k ^^^ y.extractLsb' lo k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
theorem slice_andn (x y : BitVec n) (h : lo + k ≤ n) : (x &&& ~~~y).extractLsb' lo k = x.extractLsb' lo k &&& ~~~y.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show lo + i < n by omega]
theorem rol_ror (x : W) (k : Nat) (h0 : 0 < k) (h : k < 64) : Op.eval .rol x (BitVec.ofNat 64 (64 - k)) 0 = x.rotateRight k := by
  simp only [Op.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 - k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 64 - k < 64 by omega)]
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 64 - k < 64 by omega)]; grind
set_option hygiene false in
macro "sha_form " f:term:max " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  open_body
  simp [A64.sem, ours] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have f : feat σ $f = true := F _ (.head _)
  sail_run [f] using [simdOn_spec]
  post_plain
  rw [setAll_vset128]
  refine hr.setZ (BitVec.isLt _) ?_ ?_ <;> simp only [*] <;> ours_simp [hr.lane, BitVec.setWidth_eq, slice_xor, slice_andn, BitVec.xor_assoc, slice_app_lo, slice_app_hi, slice_whole, Nat.reduceMul, Nat.reduceSub, $ls,*]))

theorem eor3 (Rd Rn Ra Rm : BitVec 5) (_ : true = true) :
    Body (decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 Rd Rn Ra Rm) [.sha3] (.sha3 .eor3 Rd.toNat Rn.toNat Rm.toNat Ra.toNat 0) none := by
  sha_form .FEAT_SHA3 []
theorem bcax (Rd Rn Ra Rm : BitVec 5) (_ : true = true) :
    Body (decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax Rd Rn Ra Rm) [.sha3] (.sha3 .bcax Rd.toNat Rn.toNat Rm.toNat Ra.toNat 0) none := by
  sha_form .FEAT_SHA3 []
theorem rax1 (Rd Rn Rm : BitVec 5) (_ : true = true) :
    Body (decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 Rd Rn Rm) [.sha3] (.sha3 .rax1 Rd.toNat Rn.toNat Rm.toNat 0 0) none := by
  sha_form .FEAT_SHA3 [rol_ror _ 63 (by omega) (by omega)]
theorem xar_lane (x : W) (k : BitVec 6) : (if k.toNat = 0 then x else Op.eval .rol x (BitVec.ofNat 64 (64 - k.toNat)) 0) = x.rotateRight k.toNat := by
  split
  · simp [*, BitVec.rotateRight, BitVec.rotateRightAux]
  · exact rol_ror _ _ (by omega) k.isLt
theorem xar (Rd Rn : BitVec 5) (imm6 : BitVec 6) (Rm : BitVec 5) (_ : true = true) :
    Body (decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar Rd Rn imm6 Rm) [.sha3] (.sha3 .xar Rd.toNat Rn.toNat Rm.toNat 0 imm6.toNat) none := by
  sha_form .FEAT_SHA3 [xar_lane]

end SailArm
