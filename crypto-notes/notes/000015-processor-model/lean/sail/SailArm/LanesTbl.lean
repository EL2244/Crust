import SailArm.LanesBase
/-! # tbl, tbx -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

theorem tbl_pick {x : BitVec 8} {tab : BitVec M} {words : List Isa.Core.Src} {c : Nat} {A : W} (hc : x.toNat < c) (h64 : c ≤ 64)
    (hw : ∀ w, w * 8 < c → Src.eval reg ld (words.getD w (.c 0)) = tab.extractLsb' (64 * w) 64) :
    tab.extractLsb' (x.toNat * 8) 8 = BitVec.setWidth 8 (if Op.ltu.eval (x.setWidth 64) (BitVec.ofNat 64 c) 0 = 0 then A else
      BitVec.setWidth 64 (BitVec.extractLsb' 0 8 (Op.shr.eval (Src.eval reg ld (words.getD (x.setWidth 64 >>> 3).toNat (.c 0)))
        (BitVec.setWidth 64 (BitVec.extractLsb' 0 3 (x.setWidth 64)) <<< 3) 0))) := by
  have := x.isLt
  have a : (x.setWidth 64 >>> 3).toNat = x.toNat / 8 := by simp [Nat.shiftRight_eq_div_pow]; omega
  have b : (BitVec.setWidth 64 (BitVec.extractLsb' 0 3 (x.setWidth 64)) <<< 3).toNat = x.toNat % 8 * 8 := by simp [Nat.shiftLeft_eq]; omega
  rw [if_neg (by simp [Op.eval, W.ofBool]; omega), a, hw _ (by omega)]
  simp only [Op.eval, b, if_pos (show x.toNat % 8 * 8 < 64 by omega)]
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show x.toNat % 8 * 8 + i < 64 by omega, show i < 64 by omega]; congr 1; omega
theorem tbl_miss {x : BitVec 8} {c : Nat} {A B : W} (hc : c ≤ x.toNat) : (if Op.ltu.eval (x.setWidth 64) (BitVec.ofNat 64 c) 0 = 0 then A else B) = A := by
  have := x.isLt
  rw [if_pos (by simp [Op.eval, W.ofBool]; omega)]
theorem mod32_succ (n k : Nat) : ((n + k) % 32 + 1) % 32 = (n + (k + 1)) % 32 := by omega

theorem xTbl (d n m : BitVec 5) (q tbx : Bool) (r : Nat) (hr4 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) :
    Body (execute_aarch64_instrs_vector_transfer_vector_table d.toNat (if q then 128 else 64) ((if q then 128 else 64) / 8) (!tbx) m.toNat n.toNat r) []
      (.tbl tbx q d.toNat (tblRegs n.toNat r) m.toNat) none := by
  open_body
  have hn := n.isLt
  have hN : (if q then 128 else 64) = 64 ∨ (if q then 128 else 64) = 128 := by cases q <;> simp
  simp only [A64.sem, table] at h1
  generalize (if q = true then 128 else 64) = N at *
  rcases hr4 with rfl | rfl | rfl | rfl <;> cases tbx <;> simp [tblRegs, List.range, List.range.loop, ours, Nat.mod_lt, Nat.mod_eq_of_lt hn] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    apply WP.elems0 (p := Prod.snd) (k := 8) (n := N / 8)
    case hn => omega
    case q =>
      intro v hv
      sail_run; post_plain
      exact Regs.vec hr (BitVec.isLt _) hN (.inl rfl) ‹_› fun j hj => (hv j hj).symm
    intro e b he he1 he2 he0
    sail_run!
    all_goals
      refine ⟨rfl, _, rfl, ?_⟩
      dsimp only
      ours_simp [hr.lane, slice_slice, E.eval, show e / 8 * 64 + 8 * (e % 8) = e * 8 by omega]
      first
      | (refine congrArg _ (tbl_pick (by omega) (by omega) fun w hw => ?_)
         rcases cases16 (j := w) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
           simp (disch := omega) only [List.getD_cons_zero, List.getD_cons_succ, Src.eval, hr.lo, hr.hi, slice_upd_in, mod32_succ, sail_simp, seval])
      | (rw [tbl_miss (by omega)]
         simp (disch := omega) only [sail_simp, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_zero] at he0 ⊢
         rw [← he0, update_self _ he1])
theorem tbl (Rd Rn : BitVec 5) (op : BitVec 1) (len : BitVec 2) (Rm : BitVec 5) (Q : BitVec 1) (_ : true = true) :
    Body (decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table Rd Rn op len Rm Q) [] (.tbl (op == 1#1) (Q == 1#1) Rd.toNat (tblRegs Rn.toNat (len.toNat + 1)) Rm.toNat) none := by
  refine .via (xTbl _ _ _ _ _ _ (by have := len.isLt; omega)) fun σ c _ K q => ?_
  rcases bv1 Q with rfl | rfl <;> rcases bv1 op with rfl | rfl <;> sail_run until [execute_aarch64_instrs_vector_transfer_vector_table] <;> exact q

end SailArm
