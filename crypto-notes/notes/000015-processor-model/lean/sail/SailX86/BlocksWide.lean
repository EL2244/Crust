import SailX86.BlocksBase
import SailX86.PBase
/-! # Widening and narrowing by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

set_option hygiene false in
macro "e_wide" : tactic => `(tactic| (e_open; all_goals (
  e_run [Vec.widen, show ∀ n, n ≤ 128 → max 128 n = 128 from fun _ => Nat.max_eq_left, show max 128 256 = 256 from rfl] [widen_z, widen_s]
  post_plain; masked_write; rw [slice_lanes hj]; elems [hr]
  all_goals (simp (disch := omega) only [mv_twice, wide_sext, Nat.zero_add, sail_simp, seval]; try (unfold Z; rfl)))))
theorem narrow_eq (a : BitVec 512) (σ) : packed_narrow_unop .PN_Trunc 32 16 a σ = .ok (lanes 256 16 fun j => a.extractLsb' (j * 32) 16) σ := by
  refine WP.eq ?_
  sail_run until [rounds]
  refine WP.lanes (n := 256) (k := 16) _ rfl (fun r j hj => ?_) (by sail_run; exact ⟨rfl, rfl⟩)
  sail_run
  refine ⟨congrArg ForInStep.yield ?_, rfl⟩
  rw [update_any (k := 16) _ _ (by omega), show ((j : Int) * 16).toNat = j * 16 by omega]
  refine congrArg (BitVec.updateSubrange' r (j * 16) 16) ?_
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [decide_eq_true (by omega), show ((j : Int) * 32).toNat = j * 32 by omega]; simp; omega
theorem evexWiden_ok : ∀ r ∈ evexWiden, r.Sound := by
  rows [evexWiden]
  iterate 7 · e_wide
  e_open
  vec_sem [EH.vl, nb, Vec.narrow] at h1
  subst h1; open_access
  refine evex_spec H hs code p F ok ?_
  run_rm [] using [narrow_eq]
  post_plain
  unmasked 16
  rw [slice_lanes hj]; elems [hr]; all_goals slices

end SailX86
