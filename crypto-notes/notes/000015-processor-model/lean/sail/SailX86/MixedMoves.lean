import SailX86.BlocksBase
import Isa.X86.Decode.Mixed
/-! # Moves, broadcast and insertion under the names for doubles -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem zero_high (x : W) : (0#64 ++ x).setWidth 512 = x.setWidth 512 := by
  ext i hi; have := BitVec.getLsbD_of_ge x i
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero]; grind
theorem vexDoubleMoves_ok : ∀ r ∈ vexDoubleMoves, r.Sound := by
  rows [vexDoubleMoves]
  · v_open; all_goals (v_run [Vec.move] []; post_plain; plain_write; elems [hr])
  · v_open; all_goals (v_run [Vec.move] []; store_words)
  · v_open
    v_run [Vec.movScalar, Vec.scalar, Vec.memOf, Option.isSome_some] []
    post_plain
    refine mv_low (by sail_inv) (reg4_lt32 ..) ?_
    simp (disch := omega) only [ours, seval]
    exact (zero_high _).trans (congrArg _ (slice_whole _).symm)
  · v_open; all_goals (v_run [Vec.movHalf, reg_is, show v < 32 by omega] []; post_plain; plain_write; each_j)
  · v_open
    v_run [Vec.movHalf, reg_is, List.range, List.range.loop, List.map] []
    post_store
    · exact bytes_one (by omega) (by simp only [Vec.pack, if_true]; elems [hr]; all_goals slices)
    · sail_inv
  · v_open
    all_goals
      v_run [mv_max, Vec.broadcast, Vec.scalar, E.trunc] []
      post_plain; plain_write
      rw [slice_bcast _ (by omega) hj]
      val_simp [ours, mv_z0 hr (reg4_lt32 ..)]
  · v_open <;> rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (v_run [show v < 32 by omega, Vec.insertBlock, mv_imm2, i0] [i0]; post_plain; plain_write; each_j)

end SailX86
