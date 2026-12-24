import SailX86.BlocksWide
import SailX86.BlocksSpread
import SailX86.ShufflesMac
import Isa.X86.Decode.Mixed
/-! # vpmovzxwq and vpinsrq from a register, valignq with a broadcast, vinserti64x4 from memory -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem evexMixed_ok : ∀ r ∈ evexMixed, r.Sound := by
  rows [evexMixed]
  · e_wide
  · refine sound_wider ?_
    e_open
    all_goals cases bc
    all_goals
      try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
      e_run [imm8_nat, Vec.alignElems] [evex_elem]
      post_plain; masked_write
      rw [slice_valign _ _ _ (by simp [isVl]) hj]; simp only [seval]; split <;> elems [hr]
  · refine sound_wider ?_
    e_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (e_run [mv_max, Vec.insertElem, Vec.scalar, Rm.op0, E.trunc, mv_imm2, i0] [i0, modrm_rm_reg]; post_plain; plain_write; rw [← hr.g _ (reg4_lt ..)]; each_j)
  · e_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (e_run [Vec.insertBlock, mv_imm2, i0] [i0]; post_plain; masked_write; each_j)

end SailX86
