import SailX86.LanesBase
/-! # Logic -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem eAndd : evexLanes[9].Sound := by
  e_lanes [Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none] using (ar_and 32)
  all_goals no_mask 32; bin_elems [ar_add]
theorem eOrd : evexLanes[10].Sound := by
  e_lanes [Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none] using (ar_or 32)
  all_goals no_mask 32; bin_elems [ar_add]
theorem eXordK : evexLanes[11].Sound := by
  e_lanes [Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, show (if aaa = 0 then 64 else 32) = 32 from if_neg e8] using (ar_xor 32)
  all_goals masked (reg5_lt ..); bin_elems [BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
theorem eTernd : evexLanes[23].Sound := by
  e_lanes [Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, imm8_nat, Vec.ternlog] using ar_or
  all_goals no_mask 32; refine tern_ours _ _ _ _ hj ?_ ?_ ?_ <;> elems [hr] <;> simp only [Z]
theorem vAndn : vexLanes[0].Sound := by
  v_lanes [Vec.andn] [] using (ln_andn 32)
  all_goals
    rw [ar_slice_and, ln_slice_not _ (by omega)]
    try simp only [Operand.v.injEq, and_true, reduceCtorEq, if_false]
    try simp only [Vec.zero, eval_ite]
    elems [hr]
    try split <;> (try subst_vars) <;> simp
theorem eSrldq : evexLanes[8].Sound := by
  e_lanes [Vec.shiftBytes, ar_imm] using ar_or
  all_goals
    no_mask 64
    rw [ln_srldq _ _ _ hj rfl]
    simp only [eval_ite, Vec.zero]; split
    · elems [hr]
    · rfl

end SailX86
