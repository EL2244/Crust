import SailX86.LanesBase
/-! # Blends; a shift by a register -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 600000
set_option maxRecDepth 20000
theorem ln_blendw (n : Nat) (a b : BitVec n) (imm : Byte) (σ) : vex_lane_bin_imm_op .VLBI_BlendW a b imm σ = .ok (lanes n 128 fun i => lanes 128 16 fun j =>
    if imm.getLsbD j then (b.extractLsb' (i * 128) 128).extractLsb' (j * 16) 16 else (a.extractLsb' (i * 128) 128).extractLsb' (j * 16) 16) σ := by
  generalize hg : (fun i => lanes 128 16 fun j =>
    if imm.getLsbD j then (b.extractLsb' (i * 128) 128).extractLsb' (j * 16) 16 else (a.extractLsb' (i * 128) 128).extractLsb' (j * 16) 16) = g
  refine WP.eq ?_
  unfold vex_lane_bin_imm_op
  sail_run
  have c : (Int.tdiv n 128 - 1 + 1 - 0).toNat = n / 128 := by rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg n)]; omega
  rw [c]
  with_reducible refine WP.lanes (k := 128) g rfl (fun r j hj => ?_) ?_
  rotate_left; · sail_run; exact ⟨rfl, rfl⟩
  have e : vex_lane_bin_imm_elem .VLBI_BlendW (a.extractLsb' (j * 128) 128) (b.extractLsb' (j * 128) 128) imm σ = .ok (g j) σ := by
    subst hg; simp only [vex_lane_bin_imm_elem]; with_reducible exact ln_blend16 ..
  sail_run until [vex_lane_bin_imm_elem]
  rw [Int.toNat_natCast, velem_eq _ (by omega), velem_eq _ (by omega)]
  refine .of_eq e ?_
  generalize g j = y
  sail_run
  refine ⟨congrArg _ ?_, rfl⟩
  rw [show ((j : Int) * 128).toNat = j * 128 by omega]
theorem ln_shl (x c : W) : Op.eval .shl x c 0 = arSh .PS_Sll x c.toNat := by
  simp only [Op.eval, arSh]; split
  · rfl
  · exact (BitVec.shiftLeft_eq_zero (by omega)).symm
theorem vBlendw : vexLanes[5].Sound := by
  v_lanes [Vec.blendI, mv_bit] [] using ln_blendw
  all_goals
    conv => rhs; rw [show j * 16 = j / 8 * 128 + j % 8 * 16 by omega, ← slice_slice (m := 128) _ (by omega), slice_lanes (by omega), slice_lanes (by omega)]
    simp (disch := omega) only [slice_slice, show j / 8 * 128 + j % 8 * 16 = j * 16 by omega]
    split <;> elems [hr]
theorem vBlendvpd : vexLanes[6].Sound := by
  v_lanes [Vec.blendV] [ln_blendv] using ar_or
  all_goals
    rw [slice_lanes hj]
    simp only [el_reg hr (hq _) (.inr (.inr (.inr rfl))) (show j * 64 + 64 ≤ 512 by omega), eval_mux, eval_ext, bit, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', seval]
    rw [decide_eq_true (show j * 64 + 63 < _ by omega)]
    cases (Z σ _).getLsbD (j * 64 + 63) <;> simp only [W.ofBool, decide_true, seval, if_true, if_false, Bool.true_and, Bool.false_eq_true] <;> elems [hr]
theorem vSllqX : vexLanes[1].Sound := by
  v_lanes [Vec.shift, Vec.isBcast, Option.any_none, reduceCtorEq, lane_el] [] using ar_or
  all_goals rw [ar_shift _ _ _ (by omega), slice_lanes hj]; elems [hr]; exact ln_shl ..
theorem eBlendmw : evexLanes[22].Sound := by
  e_lanes [Vec.blendM] using ar_or
  all_goals
    dsimp only
    apply Regs.vec (hd := reg5_lt ..)
    case hz => with_reducible first | rfl | exact (BitVec.setWidth_eq _).symm
    case R => sail_inv
    case hn => simp [isVl]
    case hk => simp [isEsize]
    case hc => rfl
    intro j hj
    rw [mask_eq' (k := 16) rfl (by omega) (by omega), slice_lanes hj]
    simp only [set_Z, kmask_set, Vec.kbit, Vec.zero, eval_ite, eval_mux, eval_ext, eval_reg, eval_c, hr.k _ ha8, bit, kmask, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    elems [hr]
    by_cases c0 : aaa = 0 <;> simp only [c0, if_true, if_false, BitVec.getLsbD_allOnes, show j < 64 by omega, decide_true]
    all_goals first | elems [hr] | (cases (K σ aaa).getLsbD j <;> rcases bv1 z with rfl | rfl <;> simp [W.ofBool])

end SailX86
