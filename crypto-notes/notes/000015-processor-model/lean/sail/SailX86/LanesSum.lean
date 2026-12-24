import SailX86.LanesBase
/-! # Sums and differences -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem eSubb : evexLanes[12].Sound := by
  e_lanes [] using (binop_spec .PB_Sub 8 (· - ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_sub]
theorem eSubw : evexLanes[13].Sound := by
  e_lanes [] using (binop_spec .PB_Sub 16 (· - ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_sub]
theorem eSubd : evexLanes[14].Sound := by
  e_lanes [] using (binop_spec .PB_Sub 32 (· - ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_sub]
theorem eAddb : evexLanes[15].Sound := by
  e_lanes [] using (binop_spec .PB_Add 8 (· + ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_add]
theorem eAddw : evexLanes[16].Sound := by
  e_lanes [] using (binop_spec .PB_Add 16 (· + ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_add]
theorem eAddd : evexLanes[17].Sound := by
  e_lanes [] using (binop_spec .PB_Add 32 (· + ·) fun _ _ _ => rfl)
  all_goals masked (reg5_lt ..); rw [slice_lanes hj]; bin_elems [ar_add]
theorem vSubw : vexLanes[2].Sound := by
  v_lanes [] [] using (binop_spec .PB_Sub 16 (· - ·) fun _ _ _ => rfl)
  all_goals rw [slice_lanes hj]; bin_elems [ar_sub]
theorem vAddw : vexLanes[3].Sound := by
  v_lanes [] [] using (binop_spec .PB_Add 16 (· + ·) fun _ _ _ => rfl)
  all_goals rw [slice_lanes hj]; bin_elems [ar_add]

end SailX86
