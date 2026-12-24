import SailX86.BlocksVex
import SailX86.BlocksCopy
import SailX86.BlocksWide
import SailX86.BlocksSpread
import SailX86.BlocksInsert
import SailX86.BlocksExtract
/-! # The rows of Decode/Blocks -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem vexBlocks_ok : ∀ r ∈ vexBlocks, r.Sound := by
  simp only [vexBlocks, List.forall_mem_append]; exact ⟨⟨vexCopies_ok, vexWiden_ok⟩, vexParts_ok⟩
theorem evexBlocks_ok : ∀ r ∈ evexBlocks, r.Sound := by
  simp only [evexBlocks, List.forall_mem_append]; exact ⟨⟨⟨⟨evexCopies_ok, evexWiden_ok⟩, evexSpread_ok⟩, evexInsert_ok⟩, evexExtract_ok⟩

end SailX86
