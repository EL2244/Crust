import SailX86.LanesBase
/-! # Shifts by a constant, by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem eSllw : evexLanes[0].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems
theorem eSraw : evexLanes[1].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems
theorem eSrlw : evexLanes[2].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems
theorem eSlld : evexLanes[5].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems
theorem eSrad : evexLanes[6].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems
theorem eSrld : evexLanes[7].Sound := by
  e_lanes [Vec.shift, ar_imm, reduceCtorEq] using ar_or
  all_goals masked hv; sh_elems

end SailX86
