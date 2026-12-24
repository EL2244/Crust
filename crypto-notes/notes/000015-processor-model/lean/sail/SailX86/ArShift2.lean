import SailX86.ArShift
/-! # Shifts by a constant -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem v_vpsrlw (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x71#8 2#3 bs h = true) : Executes bs [] (vI .vpsrlw (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsraw (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x71#8 4#3 bs h = true) : Executes bs [] (vI .vpsraw (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsllw (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x71#8 6#3 bs h = true) : Executes bs [] (vI .vpsllw (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsrld (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x72#8 2#3 bs h = true) : Executes bs [] (vI .vpsrld (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsrad (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x72#8 4#3 bs h = true) : Executes bs [] (vI .vpsrad (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpslld (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x72#8 6#3 bs h = true) : Executes bs [] (vI .vpslld (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsrlq (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x73#8 2#3 bs h = true) : Executes bs [] (vI .vpsrlq (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem v_vpsllq (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x73#8 6#3 bs h = true) : Executes bs [] (vI .vpsllq (vexShOps bs h)) := by
  vex_sh
  all_goals sh_elems
theorem e_vpsraq (bs h) (H : ehd bs = some h) (ok : evexOkSh 0x72#8 4#3 bs h = true) :
    Executes bs [.avx512] (vI .vpsraq (evexShOps bs h) h.aaa (h.z == 1#1)) := by
  evex_sh
  all_goals sh_elems
theorem e_vpsrlq (bs h) (H : ehd bs = some h) (ok : evexOkSh 0x73#8 2#3 bs h = true) :
    Executes bs [.avx512] (vI .vpsrlq (evexShOps bs h) h.aaa (h.z == 1#1)) := by
  evex_sh
  all_goals sh_elems
theorem e_vpsllq (bs h) (H : ehd bs = some h) (ok : evexOkSh 0x73#8 6#3 bs h = true) :
    Executes bs [.avx512] (vI .vpsllq (evexShOps bs h) h.aaa (h.z == 1#1)) := by
  evex_sh
  all_goals sh_elems
theorem ar_srldq (x : BitVec n) (c j : Nat) (hj : j < n / 8) (hn : n = 128 ∨ n = 256) : (packed_uniform_shift .PS_Srl 128 x (c * 8)).extractLsb' (j * 8) 8 =
    if j % 16 + c < 16 then x.extractLsb' ((j + c) * 8) 8 else 0#8 := by
  rw [ar_shift _ _ _ (by omega), show j * 8 = j / 16 * 128 + j % 16 * 8 by omega, ← slice_slice _ (show j % 16 * 8 + 8 ≤ 128 by omega), slice_lanes (by omega)]
  ext i hi; split <;> simp only [arSh, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  · rw [decide_eq_false (by omega), Bool.false_and]
theorem v_vpsrldq (bs h) (H : vhd bs = some h) (ok : vexOkSh 0x73#8 3#3 bs h = true) : Executes bs [] (vI .vpsrldq (vexShOps bs h)) := by
  vex_sh
  all_goals
    rw [show ∀ c : Nat, ((c : Int) * 8).toNat = c * 8 from fun _ => rfl, ar_srldq _ _ _ hj (by omega)]
    simp only [eval_ite, Vec.zero]; split
    · elems [hr]
    · rfl

end SailX86
