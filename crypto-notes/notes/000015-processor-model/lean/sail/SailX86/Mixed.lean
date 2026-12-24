import SailX86.MixedMoves
import SailX86.MixedShuffles
import SailX86.MixedOther
import SailX86.MixedEvex
/-! # The rows of Decode/Mixed -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem vexMixed_ok : ∀ r ∈ vexMixed, r.Sound := by
  simp only [vexMixed, List.forall_mem_append]; exact ⟨⟨vexDoubleMoves_ok, vexDoubleShuffles_ok⟩, vexOther_ok⟩

end SailX86
