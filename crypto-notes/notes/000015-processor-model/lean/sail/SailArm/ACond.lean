import SailArm.ALogic
/-! # Conditions: csel, ccmp -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 400000

def aHolds (c : BitVec 4) (n z k v : BitVec 1) : Bool :=
  let h := c.extractLsb' 1 3
  let r := if h = 0 then z == 1 else if h = 1 then k == 1 else if h = 2 then n == 1 else if h = 3 then v == 1 else if h = 4 then k == 1 && z == 0
    else if h = 5 then n == v else if h = 6 then n == v && z == 0 else true
  if c.extractLsb' 0 1 = 1 ∧ c ≠ 15 then !r else r
theorem a_bv4 (x : BitVec 4) : x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨ x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨
    x = 14#4 ∨ x = 15#4 := by revert x; decide
theorem a_condSpec (h : Total σ) : ConditionHolds c σ = .ok (aHolds c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V) σ := WP.eq (by
  generalize hn : (get σ PSTATE).N = n; generalize hz : (get σ PSTATE).Z = z; generalize hk : (get σ PSTATE).C = k; generalize hv : (get σ PSTATE).V = v
  rcases bv1 n with rfl | rfl <;> rcases bv1 z with rfl | rfl <;> rcases bv1 k with rfl | rfl <;> rcases bv1 v with rfl | rfl <;>
  rcases a_bv4 c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> sail_run [hn, hz, hk, hv] <;> exact ⟨by decide, rfl⟩)
theorem a_condEval (R : Regs reg σ) : (aCond c).holds.eval sym nx reg ld = W.ofBool (aHolds c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V) := by
  rcases a_bv4 c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [aCond, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ, Cond.holds, ours, R.n, R.z, R.c, R.v] <;>
    generalize (get σ PSTATE).N = n <;> generalize (get σ PSTATE).Z = z <;> generalize (get σ PSTATE).C = k <;> generalize (get σ PSTATE).V = v <;> revert n z k v <;> decide

theorem a_tr_tr (h : w ≤ 64) : tr w (tr w x) = tr w x := tr_wide _ h
theorem a_X31 : X σ 31 = 0#64 := by simp [X]
theorem xCsel (d n m : BitVec 5) (sf inv inc : Bool) (c : BitVec 4) :
    Body (execute_aarch64_instrs_integer_conditional_select c d.toNat (width sf) inc inv m.toNat n.toNat) [] (.csel (aSel inv inc) sf d.toNat n.toNat m.toNat (aCond c)) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  by_cases z : n.toNat = 31 ∧ m.toNat = 31 <;> cases inv <;> cases inc <;> simp [aSel, ours, z, rd_eq (show 31 < 32 by decide)] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    have e := a_condEval (c := c) (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) hr
    cases hh : aHolds c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V <;> rw [hh] at e <;> sail_run [hh, hc.sample] using [a_condSpec] <;> post_plain <;>
      ours_simp [e, A64.maskOf, hr.rd, a_X31] <;> refine hr.setX d.isLt ?_ <;> (try simp only [z.1, z.2, a_X31]) <;> rcases hw with rfl | rfl <;>
      simp [W.ofBool, tr, narrow_add, narrow_sub, BitVec.neg_eq_not_add]
theorem cselForm (Rd Rn : BitVec 5) (o2 : BitVec 1) (c : BitVec 4) (Rm : BitVec 5) (op sf : BitVec 1) (_ : true = true) :
    Body (decode_csel_aarch64_instrs_integer_conditional_select Rd Rn o2 c Rm op sf) [] (.csel (aSel (op == 1#1) (o2 == 1#1)) (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat (aCond c)) none := by
  refine .via (xCsel _ _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_conditional_select] <;> exact q

theorem a_nzcv : ∀ f : BitVec 4, BitVec.ofNat 64 (f.toNat / 8 % 2) = (f.extractLsb' 3 1).setWidth 64 ∧ BitVec.ofNat 64 (f.toNat / 4 % 2) = (f.extractLsb' 2 1).setWidth 64 ∧
    BitVec.ofNat 64 (f.toNat / 2 % 2) = (f.extractLsb' 1 1).setWidth 64 ∧ BitVec.ofNat 64 (f.toNat % 2) = (f.extractLsb' 0 1).setWidth 64 := by decide
theorem Regs.a_flags {p : ProcState} {n z c v : W} (R : Regs reg σ) (h : n = p.N.setWidth 64 ∧ z = p.Z.setWidth 64 ∧ c = p.C.setWidth 64 ∧ v = p.V.setWidth 64)
    (e : p.DIT = (get σ PSTATE).DIT) : Regs (upd (upd (upd (upd reg nLoc n) zLoc z) cLoc c) vLoc v) (SailArm.set σ PSTATE p) := R.flags h.1 h.2.1 h.2.2.1 h.2.2.2 e
theorem a_true : (W.ofBool true = 0) = False := by decide
theorem a_false : (W.ofBool false = 0) = True := by decide
set_option hygiene false in
macro "a_ccmp " hb:term : tactic => `(tactic| (
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have e := a_condEval (c := c) (sym := sym) (nx := s.rip + 4) (ld := fun _ => 0) hr
  cases hh : aHolds c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V <;> rw [hh] at e <;> sail_run [hh, hc.sample] using [a_condSpec] <;> post_plain <;>
    ours_simp [e, a_true, a_false, hr.rd, $hb:term, tr_eq (X _ _)]
  · exact hr.a_flags (a_nzcv f) rfl
  · with_reducible_and_instances first | exact hr.a_flags (add_flags hw (by decide) (add_val hw)) rfl | exact hr.a_flags (sub_flags hw (by decide) (sub_val hw)) rfl))
theorem a_lookup {a b c d : E} : let l := [(nLoc, a), (zLoc, b), (cLoc, c), (vLoc, d)]
    l.lookup nLoc = some a ∧ l.lookup zLoc = some b ∧ l.lookup cLoc = some c ∧ l.lookup vLoc = some d := ⟨rfl, rfl, rfl, rfl⟩
theorem xCcmpImm (n : BitVec 5) (sf sub : Bool) (c f : BitVec 4) (imm : BitVec (width sf)) :
    Body (execute_aarch64_instrs_integer_conditional_compare_immediate c (width sf) f imm n.toNat sub) [] (.ccmp (!sub) sf n.toNat (.imm (imm.setWidth 64)) f.toNat (aCond c)) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  have li : (imm.setWidth 64).toNat < 2 ^ w := by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) imm.isLt
  rw [if_pos li] at h1
  generalize hi : imm.setWidth 64 = i at h1
  cases sub <;> simp [ours, A64.addFlags, A64.subFlags, nz, a_lookup] at h1 <;> a_ccmp hi.symm
theorem xCcmpReg (n m : BitVec 5) (sf sub : Bool) (c f : BitVec 4) :
    Body (execute_aarch64_instrs_integer_conditional_compare_register c (width sf) f m.toNat n.toNat sub) [] (.ccmp (!sub) sf n.toNat (.reg m.toNat .lsl 0) f.toNat (aCond c)) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem, src] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  have l0 : w ≠ 0 := by omega
  cases sub <;> simp [ours, shifted, l0, A64.addFlags, A64.subFlags, nz, a_lookup] at h1 <;> a_ccmp eq_self
theorem ccmpImm (f : BitVec 4) (Rn : BitVec 5) (c : BitVec 4) (imm5 : BitVec 5) (op sf : BitVec 1) (_ : true = true) :
    Body (decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate f Rn c imm5 op sf) [] (.ccmp (!(op == 1#1)) (sf == 1#1) Rn.toNat (.imm (imm5.setWidth 64)) f.toNat (aCond c)) none := by
  have e : imm5.setWidth 64 = (imm5.setWidth (width (sf == 1#1))).setWidth 64 := by rcases bv1 sf with rfl | rfl <;> simp [width]
  rw [e]
  refine .via (xCcmpImm _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_conditional_compare_immediate] <;> exact q
theorem ccmpReg (f : BitVec 4) (Rn : BitVec 5) (c : BitVec 4) (Rm : BitVec 5) (op sf : BitVec 1) (_ : true = true) :
    Body (decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register f Rn c Rm op sf) [] (.ccmp (!(op == 1#1)) (sf == 1#1) Rn.toNat (.reg Rm.toNat .lsl 0) f.toNat (aCond c)) none := by
  refine .via (xCcmpReg _ _ _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_conditional_compare_register] <;> exact q

end SailArm
