import SailX86.BlocksBase
/-! # Moves, widening and parts of vectors by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem velem_bits_eq' (x : BitVec n) (i : BitVec 2) : velem_bits 32 x i = x.extractLsb' (i.toNat * 32) 32 := velem_eq x (by omega)
theorem vexCopies_ok : ∀ r ∈ vexCopies, r.Sound := by
  rows [vexCopies]
  · v_open; all_goals (v_run [Vec.movHalf, reg_is, show v < 32 by omega] []; post_plain; plain_write; each_j)
  · v_open; all_goals (v_run [Vec.move] []; post_plain; plain_write; elems [hr])
  · v_open; all_goals (v_run [Vec.move] []; store_words)
  · v_open; all_goals (v_run [] []; post_plain; plain_write; each_j)
  · v_open; all_goals (v_run [lane_is] []; post_plain; plain_write; each_j)
set_option hygiene false in
macro "v_wide" : tactic => `(tactic| (v_open; all_goals (
  v_run [Vec.widen, show ∀ n, n ≤ 128 → max 128 n = 128 from fun _ => Nat.max_eq_left] [widen_z, widen_s]
  post_plain; plain_write; rw [slice_lanes hj]; elems [hr]
  all_goals simp (disch := omega) only [sail_simp, seval, mv_twice, wide_sext, BitVec.setWidth_eq, Nat.zero_add])))
theorem vexWiden_ok : ∀ r ∈ vexWiden, r.Sound := by
  rows [vexWiden]
  iterate 5 · v_wide
  v_open
  all_goals
    v_run [show max 8 32 = 32 from rfl, Vec.broadcast, Vec.scalar, E.trunc] []
    post_plain; plain_write
    rw [slice_bcast _ (by omega) hj]
    val_simp [ours, mv_z0 hr (reg4_lt32 ..)]
theorem vexParts_ok : ∀ r ∈ vexParts, r.Sound := by
  rows [vexParts]
  · v_open; rcases bv2 (i8.extractLsb' 0 2) with i0 | i0 | i0 | i0
    all_goals
      v_run [Vec.extractElem, List.range, List.range.loop, List.map, show (i8.setWidth 64).toNat % 4 = (i8.extractLsb' 0 2).toNat by simp, i0] [i0, velem_bits_eq']
      post_store
      · exact bytes_one (by omega) (by simp only [Vec.pack, if_true]; elems [hr]; all_goals slices)
      · sail_inv
  · v_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals
      v_run [Vec.extractElem, List.range, List.range.loop, List.map, mv_imm2, i0] [i0, mv_velem]
      post_store
      · exact bytes_one (by omega) (by simp only [Vec.pack, if_true]; elems [hr]; all_goals slices)
      · sail_inv
  · v_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (v_run [Vec.insertElem, Vec.scalar, mv_imm2, i0] [i0]; post_plain; plain_write; each_j)
  · v_open; rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals (v_run [show v < 32 by omega, Vec.insertBlock, mv_imm2, i0] [i0]; post_plain; plain_write; each_j)
  · v_open <;> rcases bv1 (i8.extractLsb' 0 1) with i0 | i0
    all_goals
      v_run [Vec.extractBlock, mv_imm2, i0] [i0]
      first | (have := kf; store_words) | (post_plain; plain_write; each_j)

end SailX86
