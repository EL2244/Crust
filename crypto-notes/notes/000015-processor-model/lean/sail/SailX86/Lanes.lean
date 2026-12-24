import SailX86.LanesShift
import SailX86.LanesSum
import SailX86.LanesLogic
import SailX86.LanesVar
import SailX86.LanesBlend
/-! # The rows of Decode/Lanes -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem vexLanes_ok : ∀ r ∈ vexLanes, r.Sound := by
  simp only [vexLanes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨vAndn, vSllqX, vSubw, vAddw, vSrlvq, vBlendw, vBlendvpd⟩
theorem evexLanes_ok : ∀ r ∈ evexLanes, r.Sound := by
  simp only [evexLanes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨eSllw, eSraw, eSrlw, eRold, eRolq, eSlld, eSrad, eSrld, eSrldq, eAndd, eOrd, eXordK, eSubb, eSubw, eSubd, eAddb, eAddw, eAddd, eSrlvw, eRolvq, eSrlvq, eSllvd, eBlendmw, eTernd⟩

end SailX86
