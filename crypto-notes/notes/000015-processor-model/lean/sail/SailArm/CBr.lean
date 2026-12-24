import SailArm.Mem
/-! # Branches -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 1000000
variable {T : Setup}

@[sail_spec] theorem gcspcr_spec (h : Cfg σ) : GCSPCREnabled 0#2 σ = .ok false σ := WP.eq (by sail_run! [h.gcs] <;> sail_rfl)
set_option hygiene false in
/-- Post after a taken branch: the registers are left. -/
macro "post_jump" : tactic => `(tactic| (
  intros
  sail_closed
  unfold jump
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, by sail_inv, fun _ _ => by simp only [sail_simp], by simp only [sail_simp, hpc, hl], by touched⟩))
set_option hygiene false in
macro "post_fall" : tactic => `(tactic| (
  sail_closed
  exact ⟨hs, k0, s0, hr, hm, fun _ _ => rfl, by simp only [sail_simp, seval, htk, hpc], by touched⟩))
theorem target_place (h : place t = some a) : t.target = none ∨ t.target = some a := by
  cases t <;> first | exact .inl rfl | exact .inr h
set_option hygiene false in
macro "take_label" : tactic => `(tactic| (obtain ⟨l, ad, rfl, hp, hl⟩ := L _ rfl; replace hp := target_place hp))

theorem uncond (imm26 : BitVec 26) (op : BitVec 1) (_ : true = true) :
    Body (decode_b_uncond_aarch64_instrs_branch_unconditional_immediate imm26 op) [] (if op == 1#1 then .bl else .b) (some ((imm26 +++ 0#2).signExtend 64)) := by
  open_body; take_label
  rcases bv1 op with rfl | rfl <;> rcases hp with hp | hp <;> simp [A64.sem, hp] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_jump h2
    open_does
    ours_simp [hl] at B ⊢
    sail_run! [hpc, hc.el] <;> post_jump <;>
      first | sail_inv | ((repeat refine Regs.set ?_ (by decide +kernel)); exact hr.setXn (by omega) rfl)

theorem ret (Rm Rn : BitVec 5) (M A : BitVec 1) (op : BitVec 2) (Z : BitVec 1) (ok : (Rm == 0#5 && Rn == 30#5 && A == 0#1 && op == 2#2) = true) :
    Body (decode_ret_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z) [] .ret none := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ok
  open_body
  simp [A64.sem] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_jump h2
  open_does
  have hl := hr.x 30 (by omega)
  ours_simp [hl] at B ⊢
  sail_run! [hpc, hc.el] using [xread_spec (n := 30)] <;> post_jump <;> first | sail_inv | skip

theorem br (Rm Rn : BitVec 5) (M A : BitVec 1) (op : BitVec 2) (Z : BitVec 1) (ok : (Rm == 0#5 && A == 0#1 && (op == 0#2 || op == 1#2)) = true) :
    Body (decode_ret_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z) [.noBti] (.br (op == 1#2) Rn.toNat) none := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, rfl | rfl⟩ := ok
  all_goals
    open_body
    simp [A64.sem] at h1
    take_sem
    obtain ⟨rfl, rfl⟩ := step_jump h2
    open_does
    have hl := hr.x Rn.toNat (by omega)
    have f : ¬ checks T σ := F .noBti (.head _)
    have kb (ρ v) (k : Keeps T σ ρ) : Keeps T σ (set ρ BTypeNext v) := k.branch f
    ours_simp [hl] at B ⊢
    sail_run! [hpc, hc.el]
    all_goals
      intros; sail_closed; unfold jump
      refine ⟨by sail_inv, ?_, by sail_inv, ?_, by sail_inv, fun _ _ => by simp only [sail_simp], by simp only [sail_simp, hpc, hl], by touched⟩
      · repeat first | exact k0 | refine kb _ _ ?_ | refine Keeps.set ?_ (by decide +kernel) | refine Keeps.setX ?_
      · first | sail_inv | ((repeat refine Regs.set ?_ (by decide +kernel)); exact hr.setXn (by omega) rfl)

theorem xCbz (t : BitVec 5) (sf z : Bool) (o : W) : Body (execute_aarch64_instrs_branch_conditional_compare (width sf) z o t.toNat) [] (.cbz (!z) sf t.toNat) (some o) := by
  open_body; take_label
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have lw : w ≤ 64 := by omega
  rcases hp with hp | hp <;> simp [ours, hp] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_branch h2
  open_does
  have e : Op.eval .eqz (tr w (X σ t.toNat)) 0#64 0#64 = W.ofBool ((X σ t.toNat).setWidth w = 0#w) := (nz_flags hw rfl).2
  by_cases x : (X σ t.toNat).setWidth w = 0#w <;> cases z <;> ours_simp [hl, show ∀ reg ld, E.eval sym (s.rip + 4#64) reg ld ad = _ from hl, hr.rd, e, x, W.ofBool, decide_true, decide_false, seval] at B ⊢ <;> sail_run [hpc, x]
  all_goals first | (post_jump; sail_inv) | post_fall
theorem cbz (Rt : BitVec 5) (imm19 : BitVec 19) (op sf : BitVec 1) (_ : true = true) :
    Body (decode_cbz_aarch64_instrs_branch_conditional_compare Rt imm19 op sf) [] (.cbz (!(op == 0#1)) (sf == 1#1) Rt.toNat) (some ((imm19 +++ 0#2).signExtend 64)) := by
  refine .via (xCbz _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_branch_conditional_compare] <;> exact q

theorem xTbz (t : BitVec 5) (sf : Bool) (b : BitVec 1) (k : Nat) (hk : k < width sf) (o : W) :
    Body (execute_aarch64_instrs_branch_conditional_test k b (width sf) o t.toNat) [] (.tbz (b == 1#1) t.toNat k) (some o) := by
  open_body; take_label
  have hw := width_cases sf
  generalize width sf = w at *
  rcases hp with hp | hp <;> simp [A64.sem, ours, hp] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_branch h2
  open_does
  rcases bv1 ((X σ t.toNat).extractLsb' k 1) with x | x <;> rcases bv1 b with rfl | rfl <;>
    ours_simp [hl, show ∀ reg ld, E.eval sym (s.rip + 4#64) reg ld ad = _ from hl, hr.rd, x, W.ofBool, decide_true, decide_false, seval] at B ⊢ <;> sail_run [hpc, x, slice_wide]
  all_goals first | (post_jump; sail_inv) | post_fall
theorem tbz_pos : ∀ (b5 : BitVec 1) (b40 : BitVec 5), (b5 +++ b40).toNat < width (b5 == 1#1) := by decide
theorem tbz (Rt : BitVec 5) (imm14 : BitVec 14) (b40 : BitVec 5) (op b5 : BitVec 1) (_ : true = true) :
    Body (decode_tbz_aarch64_instrs_branch_conditional_test Rt imm14 b40 op b5) [] (.tbz (op == 1#1) Rt.toNat (b5 +++ b40).toNat) (some ((imm14 +++ 0#2).signExtend 64)) := by
  refine .via (xTbz _ _ _ _ (tbz_pos b5 b40) _) fun σ c _ Q q => ?_
  rcases bv1 b5 with rfl | rfl <;> sail_run until [execute_aarch64_instrs_branch_conditional_test] <;> exact q

def brTest (c : BitVec 4) (n z cf v : BitVec 1) : Bool :=
  (brCond c).holds.eval (fun _ => 0) 0 (fun l => if l = nLoc then n.setWidth 64 else if l = zLoc then z.setWidth 64 else if l = cLoc then cf.setWidth 64 else v.setWidth 64) (fun _ => 0) != 0
theorem br_cases (c : BitVec 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by
  revert c; decide
theorem brHolds (h : Total σ) : ConditionHolds c σ = .ok (brTest c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V) σ := WP.eq (by
  generalize hn : (get σ PSTATE).N = n; generalize hz : (get σ PSTATE).Z = z; generalize hc : (get σ PSTATE).C = cf; generalize hv : (get σ PSTATE).V = v
  rcases br_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> sail_run! [hn, hz, hc, hv] <;>
    refine ⟨?_, rfl⟩ <;> clear hn hz hc hv <;> revert n z cf v <;> decide)
theorem Regs.brTest (R : Regs reg σ) (c : BitVec 4) :
    ((brCond c).holds.eval sym nx reg ld = 0) = (brTest c (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V = false) := by
  unfold SailArm.brTest; rw [← R.n, ← R.z, ← R.c, ← R.v, bne_eq_false_iff_eq]
  cases brCond c <;> rfl
theorem bcond (cond : BitVec 4) (imm19 : BitVec 19) (_ : true = true) :
    Body (decode_b_cond_aarch64_instrs_branch_conditional_cond cond imm19) [] (.bcond (brCond cond)) (some ((imm19 +++ 0#2).signExtend 64)) := by
  open_body; take_label
  rcases hp with hp | hp <;> simp [A64.sem, hp] at h1
  take_sem
  obtain ⟨rfl, rfl⟩ := step_branch h2
  open_does
  cases x : brTest cond (get σ PSTATE).N (get σ PSTATE).Z (get σ PSTATE).C (get σ PSTATE).V <;> ours_simp [hl, hr.brTest, x] at B ⊢ <;> sail_run [hpc, x] using [brHolds]
  all_goals first | (post_jump; sail_inv) | post_fall

end SailArm
