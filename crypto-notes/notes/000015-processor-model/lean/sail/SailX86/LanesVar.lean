import SailX86.LanesBase
/-! # Rotations and shifts by a vector -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem ln_rol64 (x : W) (c : Byte) : Op.eval .rol x (BitVec.ofNat 64 c.toNat) 0 = x <<< (c.toNat % 64) ||| x >>> (64 - c.toNat % 64) := by
  rw [ln_rotl _ _ (Nat.mod_lt _ (by omega))]; simp only [Op.eval, BitVec.toNat_ofNat]; congr 1; omega
theorem ln_rol32 (x : BitVec 32) (c : Byte) : (Op.eval .shl (x.setWidth 64) (((BitVec.ofNat 64 c.toNat).extractLsb' 0 5).setWidth 64) 0 |||
    Op.eval .shr (x.setWidth 64) (BitVec.ofNat 64 32 - ((BitVec.ofNat 64 c.toNat).extractLsb' 0 5).setWidth 64) 0).setWidth 32 = x <<< (c.toNat % 32) ||| x >>> (32 - c.toNat % 32) := by
  have e : ((BitVec.ofNat 64 c.toNat).extractLsb' 0 5).setWidth 64 = BitVec.ofNat 64 (c.toNat % 32) ∧ BitVec.ofNat 64 32 - BitVec.ofNat 64 (c.toNat % 32) = BitVec.ofNat 64 (32 - c.toNat % 32) := by
    revert c; decide +kernel
  rw [e.1, e.2, shl_nat _ (by omega), shr_nat _ (by omega)]
  generalize c.toNat % 32 = k
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have := BitVec.getLsbD_of_ge x (32 - k + i); grind
theorem eRold : evexLanes[3].Sound := by
  e_lanes [ar_imm, Vec.rot, show Nat.log2 32 = 5 by decide] using ar_or
  all_goals masked hv; rw [ln_rotate _ _ (.inl rfl), slice_lanes hj]; elems [hr]; exact ln_rol32 ..
theorem eRolq : evexLanes[4].Sound := by
  e_lanes [ar_imm, lane_el] using ar_or
  all_goals masked hv; rw [ln_rotate _ _ (.inr rfl), slice_lanes hj]; elems [hr]; exact ln_rol64 ..
theorem eSrlvw : evexLanes[18].Sound := by
  e_lanes [Vec.shiftV, reduceCtorEq] using (binop_spec .PB_Srl 16 srlv srlv_spec)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; elems [hr]; exact srlv_ours _ _ (.inl rfl)
theorem eRolvq : evexLanes[19].Sound := by
  e_lanes [] using (binop_spec .PB_Rol 64 _ rolv_spec)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; elems [hr]; rfl
theorem eSrlvq : evexLanes[20].Sound := by
  e_lanes [Vec.shiftV, reduceCtorEq] using (binop_spec .PB_Srl 64 srlv srlv_spec)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; elems [hr]; exact srlv_ours64 ..
theorem eSllvd : evexLanes[21].Sound := by
  e_lanes [Vec.shiftV, reduceCtorEq] using (binop_spec .PB_Sll 32 sllv sllv_spec)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; elems [hr]; exact sllv_ours _ _ (.inl rfl)
theorem vSrlvq : vexLanes[4].Sound := by
  v_lanes [Vec.shiftV, reduceCtorEq] [vex_elem] using (binop_spec .PB_Srl 64 srlv srlv_spec)
  all_goals rw [slice_lanes hj]; elems [hr]; exact srlv_ours64 ..

end SailX86
