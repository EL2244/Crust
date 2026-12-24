import SailArm.MemG2
/-! # Loads and stores of one general register at a register offset -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000

def mrTy (x : BitVec 3) : ExtendType := if x = 2#3 then .ExtendType_UXTW else if x = 3#3 then .ExtendType_UXTX else if x = 6#3 then .ExtendType_SXTW else .ExtendType_SXTX
def mrOff (x : BitVec 3) (v : W) (k : Nat) : W := (if x = 2#3 then (v.setWidth 32).setWidth 64 else if x = 6#3 then (v.setWidth 32).signExtend 64 else v) <<< k
theorem mr_app (x : BitVec n) (y : BitVec m) (i : Nat) : @BitVec.getLsbD (no_index (n + m)) (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) i =
    if i < m then y.getLsbD i else x.getLsbD (i - m) := BitVec.getLsbD_append
theorem mr_cases (x : BitVec 3) : x = 2#3 ∨ x = 3#3 ∨ x = 6#3 ∨ (x ≠ 2#3 ∧ x ≠ 3#3 ∧ x ≠ 6#3) := by revert x; decide
theorem mrExtend {m k : Nat} (x : BitVec 3) (h : Total σ) (hm : m < 32) (hk : k ≤ 4) : ExtendReg m (mrTy x) k 64 σ = .ok (mrOff x (X σ m) k) σ := WP.eq (by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases mr_cases x with rfl | rfl | rfl | ⟨a, b, c⟩ <;> simp only [mrTy, mrOff, *, if_true, if_false, BitVec.reduceEq] <;>
  rcases this with rfl | rfl | rfl | rfl | rfl <;> sail_run <;> refine ⟨?_, rfl⟩ <;> generalize X σ m = v <;> ext i hi <;>
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, mr_app, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
      BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_zero] <;> grind)
def mrE (x : BitVec 3) (m k : Nat) : E := (A64.ext (mrExt x) (rdE (if x = 2#3 ∨ x = 6#3 then 32 else 64) m)).shl k
theorem mrAddr (x : BitVec 3) (m : BitVec 5) (n k : Nat) :
    Addr.eval (.idx n m.toNat (mrExt x) k) = if 4 < k then none else (base n).bind fun b => some (b.add (mrE x m.toNat k), [], Addr.eval.req n) := by
  rcases mr_cases x with rfl | rfl | rfl | ⟨a, b, c⟩ <;> simp [Addr.eval, mrE, mrExt, ours, *]
theorem mrEval (R : Regs reg σ) (x : BitVec 3) (m : BitVec 5) (hk : k ≤ 4) : (mrE x m.toNat k).eval sym nx reg ld = mrOff x (X σ m.toNat) k := by
  rcases mr_cases x with rfl | rfl | rfl | ⟨a, b, c⟩ <;> simp only [mrE, mrExt, mrOff, *, if_true, if_false, BitVec.reduceEq, or_false, or_true, or_self, false_or] <;>
  ours_simp [A64.ext, R.rd, tr_eq, BitVec.setWidth_eq, mg_low, BitVec.setWidth_setWidth_of_le]
theorem mr_bit : ∀ x : BitVec 3, x.getLsbD 1 = true → ¬ x.extractLsb' 1 1 = 0#1 := by decide
set_option hygiene false in
macro "mr_open" : tactic => `(tactic| (
  by_cases hk : 4 < k <;> rcases orSp_cases n with ⟨hn, e⟩ | ⟨hn, e⟩ <;>
  simp [A64.sem, e, hk, loadInto, storeFrom, mrAddr, Addr.writes, Addr.base, base_lt, req_lt, hn, ours, Option.bind_eq_some_iff] at h1 <;> take_sem))
theorem xLdr (t n m : BitVec 5) (x : BitVec 3) (k b : Nat) (hb : isBytes b) (sg sf tc : Bool) :
    Body (execute_aarch64_instrs_memory_single_general_register (8 * b) (mrTy x) m.toNat .MemOp_LOAD n.toNat false false (width sf) false k sg t.toNat tc false false) []
      (.ld b sg sf t.toNat (.idx (orSp n) m.toNat (mrExt x) k)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> cases sg <;> cases sf <;> mr_open
  all_goals
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_load h2
    rw [eval_add] at ha
    open_does
    rw [mrEval hr _ _ (by omega)] at ha
    have c : Can T (·.r) _ _ := A
    try (have al : (get σ SP_EL0).toNat % 16 = 0 := by rw [← hr.sp]; exact sp_aligned (rq _ (.head _)))
    ours_simp [hr.sp, hr.x] at ha
    sail_run! [width, hc.el, hc.sample, hn, ← ha] using [mrExtend x] <;> post_plain <;> ours_simp [width, tr_eq] <;> regs_split <;> load_vals 8 [mg_low, mg_wide, mg_sext]
theorem xStr (t n m : BitVec 5) (x : BitVec 3) (k b : Nat) (hb : isBytes b) (tc : Bool) :
    Body (execute_aarch64_instrs_memory_single_general_register (8 * b) (mrTy x) m.toNat .MemOp_STORE n.toNat false false (if b = 8 then 64 else 32) false k false t.toNat tc false false) []
      (.st b t.toNat (.idx (orSp n) m.toNat (mrExt x) k)) none := by
  open_body
  rcases hb with rfl | rfl | rfl | rfl <;> mr_open
  all_goals
    obtain ⟨a, ha, rfl, rfl, rq⟩ := step_store h2
    rw [eval_add] at ha
    open_does
    rw [mrEval hr _ _ (by omega)] at ha
    have c : Can T (·.w) _ _ := A
    try (have al : (get σ SP_EL0).toNat % 16 = 0 := by rw [← hr.sp]; exact sp_aligned (rq _ (.head _)))
    ours_simp [hr.sp, hr.x] at ha
    ours_simp [hr.rd]
    sail_run! [width, hc.el, hc.sample, hn, ← ha] using [mrExtend x] <;> post_store <;> regs_split
theorem mrDecode {x : BitVec 3} (h : x.getLsbD 1 = true) : DecodeRegExtend x σ = .ok (mrTy x) σ := WP.eq (by
  rcases bv3 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exact absurd h (by decide)) | (sail_run; sail_rfl))
theorem oneReg (Rt Rn : BitVec 5) (S : BitVec 1) (x : BitVec 3) (Rm : BitVec 5) (opc size : BitVec 2) (ok : (x.getLsbD 1 && oneOk false Rt Rn opc size) = true) :
    Body (decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register Rt Rn S x Rm opc size) [] (oneIns Rt opc size (.idx (orSp Rn) Rm.toNat (mrExt x) (if S = 1#1 then size.toNat else 0))) none := by
  obtain ⟨hx, ok⟩ := Bool.and_eq_true_iff.1 ok
  have h1 := mr_bit x hx
  rcases bv1 S with rfl | rfl <;> rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv2 opc with rfl | rfl | rfl | rfl <;> simp [oneOk] at ok <;>
  first | refine .via (xStr Rt Rn Rm x _ _ (by simp [isBytes]) true) fun σ c _ Q q => ?_
        | refine .via (xLdr Rt Rn Rm x _ _ (by simp [isBytes]) _ _ true) fun σ c _ Q q => ?_
  all_goals
    sail_run [h1] using [mrDecode hx] until [execute_aarch64_instrs_memory_single_general_register]
    exact q

end SailArm
