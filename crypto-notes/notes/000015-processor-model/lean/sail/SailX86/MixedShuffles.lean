import SailX86.BlocksBase
import SailX86.ShufflesMac
import SailX86.LanesBase
import Isa.X86.Decode.Mixed
/-! # vshufpd, vpermpd, vpermilpd and vpalignr by VEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem align_lanes (n : Nat) (a b : BitVec n) (imm : Byte) (σ) : vex_lane_bin_imm_op .VLBI_Palignr a b imm σ =
    .ok (lanes n 128 fun i => ((a.extractLsb' (i * 128) 128 ++ b.extractLsb' (i * 128) 128) >>> (imm.toNat * 8)).extractLsb' 0 128) σ := by
  generalize hg : (fun i => ((a.extractLsb' (i * 128) 128 ++ b.extractLsb' (i * 128) 128) >>> (imm.toNat * 8)).extractLsb' 0 128) = g
  refine WP.eq ?_
  unfold vex_lane_bin_imm_op
  sail_run
  have c : (Int.tdiv n 128 - 1 + 1 - 0).toNat = n / 128 := by rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg n)]; omega
  rw [c]
  with_reducible refine WP.lanes (k := 128) g rfl (fun r j hj => ?_) ?_
  rotate_left; · sail_run; exact ⟨rfl, rfl⟩
  have e : vex_lane_bin_imm_elem .VLBI_Palignr (a.extractLsb' (j * 128) 128) (b.extractLsb' (j * 128) 128) imm σ = .ok (g j) σ := by subst hg; rfl
  sail_run until [vex_lane_bin_imm_elem]
  rw [Int.toNat_natCast, velem_eq _ (by omega), velem_eq _ (by omega)]
  refine .of_eq e ?_
  generalize g j = y
  sail_run
  refine ⟨congrArg _ ?_, rfl⟩
  rw [show ((j : Int) * 128).toNat = j * 128 by omega]
theorem align_byte {n j c : Nat} (a b : BitVec n) (h : j < n / 8) (hn : n % 128 = 0) :
    (lanes n 128 fun i => ((a.extractLsb' (i * 128) 128 ++ b.extractLsb' (i * 128) 128) >>> (c * 8)).extractLsb' 0 128).extractLsb' (j * 8) 8 =
      if j % 16 + c < 16 then b.extractLsb' ((j / 16 * 16 + (j % 16 + c)) * 8) 8 else if j % 16 + c < 32 then a.extractLsb' ((j / 16 * 16 + (j % 16 + c) - 16) * 8) 8 else 0#8 := by
  rw [show j * 8 = j / 16 * 128 + j % 16 * 8 by omega, ← slice_slice _ (show j % 16 * 8 + 8 ≤ 128 by omega), slice_lanes (by omega)]
  ext i hi
  repeat' split
  all_goals simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero, Nat.zero_add]
  · rw [decide_eq_true (by omega), if_pos (by omega), decide_eq_true (by omega), Bool.true_and, Bool.true_and]; congr 1; omega
  · rw [decide_eq_true (by omega), if_neg (by omega), decide_eq_true (by omega), Bool.true_and, Bool.true_and]; congr 1; omega
  · rw [if_neg (by omega), decide_eq_false (p := _ - _ < _) (by omega), Bool.false_and, Bool.and_false]
theorem vexDoubleShuffles_ok : ∀ r ∈ vexDoubleShuffles, r.Sound := by
  rows [vexDoubleShuffles]
  · v_open
    all_goals
      v_run [show v < 32 by omega, imm8_nat, lane_el] []
      post_plain; plain_write
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals first | omega | skip
      all_goals
        simp (disch := omega) only [slice_app_lo, slice_app_hi, slice_whole, seval, if_true, if_false]
        elems [hr]
        rw [← bit_nat, blend_bit]; generalize i8.extractLsb' _ 1 = c
        rcases bv1 c with rfl | rfl <;> simp
  · v_open
    all_goals
      v_run [Vec.permQ, Vec.shuf4, Vec.width, imm8_nat, List.headD_cons] []
      post_plain; plain_write
      rw [slice_permq _ _ hj]; elems [hr]
  · v_open
    all_goals
      v_run [imm8_nat, lane_el] []
      post_plain; plain_write
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals first | omega | skip
      all_goals
        elems [hr]
        simp (disch := omega) only [slice_slice, slice_update_in, slice_update_other, slice_whole, bit_nat, seval]
        congr 1; omega
  · v_open
    all_goals
      vec_sem [show v < 32 by omega, nb, imm8_nat, Vec.alignBytes] at h1
      subst h1
      open_access
      refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
      run_rm [hi] using [align_lanes]
      post_plain; plain_write
      rw [align_byte _ _ hj rfl]
      simp only [eval_ite, Vec.zero]
      repeat' split
      all_goals first | rfl | elems [hr]

end SailX86
