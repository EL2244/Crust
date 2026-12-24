import SailArm.Mem
import SailArm.LanesBase
import Isa.A64.Forms.Other
/-! # clz, rbit, rev, prfm -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- the highest bit among the first k -/
def top (x : BitVec n) : Nat → Int
  | 0 => -1
  | k + 1 => if x.getLsbD k then k else top x k
theorem top_eq (x : BitVec n) (k : Nat) : top x k = if x.toNat % 2 ^ k = 0 then -1 else ((x.toNat % 2 ^ k).log2 : Int) := by
  induction k with
  | zero => simp [top, Nat.mod_one]
  | succ k ih =>
    have l : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [top, ih, Nat.mod_pow_succ, show x.toNat / 2 ^ k % 2 = (x.getLsbD k).toNat from (Nat.toNat_testBit ..).symm]
    cases x.getLsbD k
    · simp
    · have : (x.toNat % 2 ^ k + 2 ^ k).log2 = k := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩
      simp [this]
theorem down_top (x : BitVec n) (f : Int → Unit → ExceptM Int (ForInStep Unit)) (hf : ∀ j : Nat, f j () = if x.getLsbD j then .error j else .ok (.yield ())) (hi : Int) (h) (k : Nat) (hs) (l : (k : Int) - 1 ≤ hi) :
    IntRange.forIn'.loop { start := hi, stop := 0, step := -1, step_pos := h } (fun i _ => f i) () ((k : Int) - 1) hs = if top x k = -1 then .ok () else .error (top x k) := by
  induction k with
  | zero => rw [IntRange.forIn'.loop, dif_neg (by simp [Membership.mem])]; rfl
  | succ k ih =>
    rw [IntRange.forIn'.loop, dif_pos (by simp [Membership.mem]; omega)]
    have e : ((k + 1 : Nat) : Int) - 1 = k := by omega
    simp only [e, hf, top]
    by_cases c : x.getLsbD k = true
    · simp only [if_pos c]; rw [if_neg (by omega)]; rfl
    · simp only [if_neg c]; exact ih (by simp) (by omega)
theorem hsb_top (x : BitVec n) : HighestSetBit x = top x n := by
  unfold HighestSetBit
  have := down_top x (fun i r => if (BitVec.join1 [BitVec.access x i.toNat] == 1#1) = true then (do let y ← throw i; pure PUnit.unit; pure (ForInStep.yield y)) else (do let y ← pure (); pure PUnit.unit; pure (ForInStep.yield y)))
    (fun j => by
      simp only [Int.toNat_natCast, join1_access]
      have : (x.extractLsb' j 1 == 1#1) = x.getLsbD j := by
        rw [show x.extractLsb' j 1 = BitVec.ofBool (x.getLsbD j) by ext i hi; simp [show i = 0 by omega, ← BitVec.getLsbD_eq_getElem]]; cases x.getLsbD j <;> rfl
      rw [this]; cases x.getLsbD j <;> rfl) ((n : Int) - 1) (by omega) n (by simp) (Int.le_refl _)
  refine (congrArg (fun m : ExceptM Int Unit => ExceptM.run (m >>= fun _ => pure (-1))) this).trans ?_
  split
  · exact Eq.symm ‹_›
  · rfl
theorem clz_eq (x : BitVec n) : CountLeadingZeroBits x = if x.toNat = 0 then (n : Int) else n - 1 - x.toNat.log2 := by
  simp only [CountLeadingZeroBits, Sail.BitVec.length, hsb_top, top_eq, Nat.mod_eq_of_lt x.isLt]; split <;> omega
theorem log_lt (x : BitVec n) (h : x.toNat ≠ 0) : x.toNat.log2 < n := (Nat.log2_lt h).2 x.isLt
theorem xClz (d n : BitVec 5) (sf : Bool) : Body (execute_aarch64_instrs_integer_arithmetic_cnt d.toNat (width sf) n.toNat .CountOp_CLZ) [] (.unary .clz sf d.toNat n.toNat) none := by
  open_body
  cases sf <;> simp [A64.sem, ours, width] at h1 ⊢
  all_goals
    subst h1
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    post_plain
    ours_simp [hr.rd]
    refine hr.setX d.isLt ?_
  · generalize hx : (X σ n.toNat).setWidth 32 = x
    have := log_lt x
    rw [subr31, clz_eq, tr_eq (X _ _), hx]; apply BitVec.eq_of_toNat_eq
    by_cases z : x.toNat = 0 <;> simp [Op.eval, tr, ← BitVec.toNat_inj, z, Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by omega), BitVec.toNat_sub] <;> omega
  · have := log_lt (X σ n.toNat)
    rw [subr63, clz_eq]; apply BitVec.eq_of_toNat_eq
    by_cases z : (X σ n.toNat).toNat = 0 <;> simp [Op.eval, ← BitVec.toNat_inj, z] <;> omega
theorem clz (Rd Rn : BitVec 5) (op sf : BitVec 1) (ok : (op == 0#1) = true) :
    Body (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn op sf) [] (.unary .clz (sf == 1#1) Rd.toNat Rn.toNat) none := by
  cases eq_of_beq ok
  refine .via (xClz _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_cnt] <;> exact q

theorem eval_rbit {w : Nat} (hw : w ≤ 64) (j : Nat) : ((reverseBits w a).eval sym nx reg ld).getLsbD j = (decide (j < w) && (a.eval sym nx reg ld).getLsbD (w - 1 - j)) := by
  have (k) (hk : k ≤ w) : (((List.range k).foldl (fun acc i => E.or acc ((a.ext i 1).shl (w - 1 - i))) (.c 0)).eval sym nx reg ld).getLsbD j =
      (decide (j < w) && decide (w - k ≤ j) && (a.eval sym nx reg ld).getLsbD (w - 1 - j)) := by
    induction k with
    | zero => simp [ours]; omega
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, eval_or, eval_shl (by omega), eval_ext, BitVec.getLsbD_or, ih (by omega)]
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases c : j = w - 1 - k
      · subst c; simp [show w - 1 - (w - 1 - k) = k by omega, show w - 1 - k < 64 by omega, show w - 1 - k < w by omega, show w - (k + 1) ≤ w - 1 - k by omega]
      · by_cases c' : j < w - 1 - k
        · simp [c', show ¬ w - k ≤ j by omega, show ¬ w - (k + 1) ≤ j by omega]
        · simp [show ¬ j - (w - 1 - k) < 1 by omega, show w - k ≤ j by omega, show w - (k + 1) ≤ j by omega]
  rw [reverseBits, this w (Nat.le_refl _)]; simp
theorem WP.rbit {w : Nat} {r0 : BitVec w} {Q : BitVec w → St → Prop} {body : Int → BitVec w → SailM (ForInStep (BitVec w))} (x : BitVec w)
    (hs : ∀ (i : Nat) r, i < w → body i r = Pure.pure (.yield (BitVec.updateSubrange' r (w - 1 - i) 1 (x.extractLsb' i 1))))
    (q : ∀ r : BitVec w, (∀ j < w, r.getLsbD j = x.getLsbD (w - 1 - j)) → Q r σ) : WP (SailArm.rounds body w 0 r0) σ Q F := by
  refine WP.rounds (fun k r τ => τ = σ ∧ ∀ j < w, w - k ≤ j → r.getLsbD j = x.getLsbD (w - 1 - j)) w 0 ⟨rfl, fun _ _ _ => by omega⟩ ?_ fun r τ h => h.1 ▸ q r fun j hj => h.2 j hj (by omega)
  rintro k r τ hk ⟨rfl, h⟩
  rw [Int.zero_add, hs k r hk]
  refine .pure' ⟨_, rfl, rfl, fun j hj c => ?_⟩
  rw [getLsbD_update]; split
  · simp [hj, show j - (w - 1 - k) = 0 by omega, show w - 1 - j = k by omega]
  · exact h j hj (by omega)
theorem xRbit (d n : BitVec 5) (sf : Bool) : Body (execute_aarch64_instrs_integer_arithmetic_rbit d.toNat (width sf) n.toNat) [] (.unary .rbit sf d.toNat n.toNat) none := by
  open_body
  cases sf <;> simp [A64.sem, ours, width] at h1 ⊢
  all_goals
    subst h1
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run until [rounds]
    refine WP.rbit ((X σ n.toNat).setWidth _) (fun i r hi => ?_) fun r hj => ?_
    · refine congrArg (fun v => (Pure.pure (ForInStep.yield v) : SailM _)) ?_
      simp only [Int.toNat_natCast, join1_access, Bit, BitVec.update, BitVec.setWidth_eq, access_eq, slice_whole]
      congr 1; omega
    sail_run
    post_plain
    ours_simp [hr.rd]
    refine hr.setX d.isLt ?_
    ext j hj'
    simp (disch := omega) only [← BitVec.getLsbD_eq_getElem, tr, BitVec.getLsbD_setWidth, eval_rbit, hr.rd n.isLt]
    by_cases c : j < 32 <;> simp (disch := omega) only [c, hj, hj', decide_true, decide_false, Bool.true_and, Bool.false_and, BitVec.getLsbD_setWidth, decide_eq_true, BitVec.setWidth_eq, BitVec.getLsbD_of_ge]
theorem rbit (Rd Rn : BitVec 5) (sf : BitVec 1) (_ : true = true) :
    Body (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit Rd Rn sf) [] (.unary .rbit (sf == 1#1) Rd.toNat Rn.toNat) none := by
  refine .via (xRbit _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_rbit] <;> exact q

theorem xRev (d n : BitVec 5) (sf : Bool) : Body (execute_aarch64_instrs_integer_arithmetic_rev (width sf) d.toNat (width sf) n.toNat) [] (.unary .rev sf d.toNat n.toNat) none := by
  open_body
  cases sf <;> simp [A64.sem, ours, width] at h1 ⊢
  all_goals
    subst h1
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    post_plain
    ours_simp [hr.rd, reverseBytes, List.range, List.range.loop, List.foldl, seval]
    refine hr.setX d.isLt ?_
    generalize X σ n.toNat = x
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, tr, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', getLsbD_update, BitVec.getLsbD_zero]
    have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    rcases this with c | c | c | c | c | c | c | c <;> simp (disch := omega) only [decide_eq_true, decide_eq_false, if_pos, if_neg, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false]
theorem rev (Rd Rn : BitVec 5) (opc : BitVec 2) (sf : BitVec 1) (ok : (if sf == 1#1 then opc == 3#2 else opc == 2#2) = true) :
    Body (decode_rev_aarch64_instrs_integer_arithmetic_rev Rd Rn opc sf) [] (.unary .rev (sf == 1#1) Rd.toNat Rn.toNat) none := by
  refine .via (xRev _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> cases eq_of_beq ok <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_rev] <;> exact q

theorem prfm (Rt Rn : BitVec 5) (imm : BitVec 12) (opc size : BitVec 2) (ok : (opc == 2#2 && size == 3#2) = true) :
    Body (decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm opc size) [] (.prfm (mode false false Rn (imm.setWidth 64 <<< 3))) none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok; obtain ⟨rfl, rfl⟩ := ok
  open_body
  rcases orSp_cases Rn with ⟨hn, e⟩ | ⟨hn, e⟩ <;> simp [A64.sem, mode, e, Addr.eval, base_lt, hn, ours] at h1
  all_goals
    subst h1
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have pf (a op) (ρ : St) : Prefetch a op ρ = .ok () ρ := by
      unfold Prefetch; generalize Sail.BitVec.extractLsb op 4 3 = x; rcases bv2 x with rfl | rfl | rfl | rfl <;> rfl
    sail_run [hc.el, hc.sample, hn] using [pf]
    post_plain
    exact hr

end SailArm
