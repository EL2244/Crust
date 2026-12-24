import SailX86.BlocksBase
/-! # Insertion by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem evexInsert_ok : ∀ r ∈ evexInsert, r.Sound := by
  rows [evexInsert]
  · e_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (e_run [Vec.insertElem, Vec.scalar, mv_imm2, i0] [i0]; post_plain; plain_write; each_j)
  · e_open
    all_goals two_bits
    all_goals (e_run [Vec.insertBlock, mv_imm2, mv_imm4, i0, i1] [i0, i1]; post_plain; unmasked 32; each_j)
  · e_open
    all_goals two_bits
    all_goals (e_run [Vec.insertBlock, mv_imm2, mv_imm4, i0, i1] [i0, i1]; post_plain; masked_write; each_j)
  · e_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (e_run [Vec.insertBlock, mv_imm2, i0] [i0]; post_plain; masked_write; each_j)

end SailX86
