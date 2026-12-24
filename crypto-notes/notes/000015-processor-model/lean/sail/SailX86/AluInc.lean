import SailX86.AluTest
/-! # inc, dec, cmp on bytes -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
def stepF (sub : Bool) (w : Nat) (a : E) : E × List (Loc × E) := ((aluF (if sub then .ALU_SUB else .ALU_ADD) w a (.c 1)).1, (aluF (if sub then .ALU_SUB else .ALU_ADD) w a (.c 1)).2.tail)
theorem sem_inc (d) : semS .inc [d] = unary d (stepF false) := rfl
theorem sem_dec (d) : semS .dec [d] = unary d (stepF true) := rfl
def Fl3 (sub : Bool) (x : BitVec w) (of sf zf : BitVec 1) : Prop := ∃ cf, Fl (if sub then .ALU_SUB else .ALU_ADD) x 1#w 0#1 cf of sf zf
theorem bit_ex (b : Bool) : ((if b then 1#1 else 0#1).setWidth 64) = W.ofBool b := by cases b <;> rfl
theorem inc_spec {x : BitVec w} (t : Total σ) (hw : isW w) (q : ∀ of af sf zf pf, Fl3 false x of sf zf → Q (x + 1#w) (set (set (set (set (set σ OF of) AF af) SF sf) ZF zf) PF pf)) : WP (exec_inc x) σ Q F := by
  rcases hw with rfl | rfl | rfl <;> sail_run using [szp_spec] <;> refine q _ _ _ _ _ ⟨_, bit_ex _, ?_, ‹_›⟩ <;> first | exact al_ofAdd8 x 1#8 0#1 | exact al_ofAdd32 x 1#32 0#1 | exact al_ofAdd64 x 1#64 0#1
theorem dec_spec {x : BitVec w} (t : Total σ) (hw : isW w) (q : ∀ of af sf zf pf, Fl3 true x of sf zf → Q (x - 1#w) (set (set (set (set (set σ OF of) AF af) SF sf) ZF zf) PF pf)) : WP (exec_dec x) σ Q F := by
  rcases hw with rfl | rfl | rfl <;> sail_run using [szp_spec] <;> refine q _ _ _ _ _ ⟨_, bit_ex _, ?_, ‹_›⟩ <;> first | exact al_ofSub8 x 1#8 0#1 | exact al_ofSub32 x 1#32 0#1 | exact al_ofSub64 x 1#64 0#1
section
variable {w : Nat} {x : BitVec w} {a : E} {af pf of sf zf : BitVec 1} {reg : Loc → W}
theorem one_wide (hw : isW w) : (E.c 1).eval sym nx reg ld = (1#w).setWidth 64 := by rcases hw with rfl | rfl | rfl <;> rfl
theorem step_flags (h : Fl3 sub x of sf zf) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) :
    (stepF sub w a).2.map (fun p => (p.1, p.2.eval sym nx reg ld)) = [(Loc.of, of.setWidth 64), (Loc.zf, zf.setWidth 64), (Loc.sf, sf.setWidth 64)] ∧
    ((stepF sub w a).1.eval sym nx reg ld).setWidth w = if sub then x - 1#w else x + 1#w := by
  obtain ⟨cf, h1, h2, h3⟩ := h
  have l : w ≤ 64 := by unfold isW at hw; omega
  have o := one_wide (sym := sym) (nx := nx) (reg := reg) (ld := ld) hw
  have v : ((stepF sub w a).1.eval sym nx reg ld).setWidth w = if sub then x - 1#w else x + 1#w := by
    cases sub <;> simp only [stepF, aluF, eval_add, eval_sub, ea, o, al_narrow _ _ 0#1 l, Bool.false_eq_true, if_true, if_false]
  refine ⟨?_, v⟩
  cases sub <;> have z := sz_vals hw h3 v <;> rw [h2, ← z] <;> simp only [stepF, aluF, aluC, addFlags, subFlags, List.tail, List.map, eval_op, ea, o, Bool.false_eq_true, if_true, if_false] <;> rfl
theorem Regs.step (h : Fl3 sub x of sf zf) (R : Regs reg σ) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) :
    Regs (setAll reg ((stepF sub w a).2.map fun p => (p.1, p.2.eval sym nx reg ld))) (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ OF of) AF af) SF sf) ZF zf) PF pf) := by
  rw [(step_flags h hw ea).1]; simp only [setAll_cons, setAll_nil]
  rw [upd_comm (a := Loc.zf) (by decide)]
  exact (((((R.setOF rfl).set (by decide +kernel)).setSF rfl).setZF rfl).set (by decide +kernel))
theorem Regs.stepG {d : Nat} {v v' : W} (h : Fl3 sub x of sf zf) (R : Regs reg σ) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) (hd : d < 16)
    (hv : v = tr w ((stepF sub w a).1.eval sym nx reg ld)) (hv' : v' = (if sub then x - 1#w else x + 1#w).setWidth 64) :
    Regs (setAll (upd reg d v) ((stepF sub w a).2.map fun p => (p.1, p.2.eval sym nx reg ld)))
      (SailX86.setG (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ OF of) AF af) SF sf) ZF zf) PF pf) d v') := by
  rw [upd_last hd _ (by rw [(step_flags h hw ea).1]; simp [loc_c])]
  exact (Regs.step h R hw ea).setG hd (by rw [hv, hv', tr, (step_flags h hw ea).2])
end
set_option hygiene false in
macro "step_done" : tactic => `(tactic| (
  have hf := ‹Fl3 _ _ _ _ _›
  try simp only [sail_simp] at hf
  first
  | have := kf
    post_store
    · refine bytes_one (by omega) (Eq.trans (step_flags hf ?_ ?_).2 ?_)
      · simp [isW]
      · alu_in
      · simp only [sail_simp, seval, Bool.false_eq_true, if_true, if_false, BitVec.setWidth_eq]
    · dsimp only; refine Regs.stored (Regs.step hf ?_ ?_ ?_)
      · sail_inv
      · simp [isW]
      · alu_in
  | post_plain
    simp only [sail_simp]
    refine Regs.stepG hf ?_ ?_ ?_ (reg4_lt ..) ?_ ?_
    · sail_inv
    · simp [isW]
    · alu_in
    · with_reducible first | exact tr64.symm | rfl
    · simp only [sail_simp, Bool.false_eq_true, if_true, if_false, BitVec.setWidth_eq]))
theorem incRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xff#8 && regF bs h.k == 0#3 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .inc [(h.rm bs h.k).op h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w
  all_goals
    un_sem [sem_inc]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg] using [inc_spec]
    step_done
theorem decRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xff#8 && regF bs h.k == 1#3 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .dec [(h.rm bs h.k).op h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w
  all_goals
    un_sem [sem_dec]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg] using [dec_spec]
    step_done
/-- a register of 8 bits, as ours numbers it -/
def byteOfReg (σ : St) (rex : Bool) (n : Nat) : BitVec 8 := if !rex ∧ 4 ≤ n ∧ n ≤ 7 then (G σ (n - 4)).extractLsb' 8 8 else (G σ n).setWidth 8
theorem read8_spec {n : Nat} (t : Total σ) : read_gpr_ref (os := 8) ⟨n, rex⟩ σ = .ok (byteOfReg σ rex n) σ := WP.eq (by
  unfold byteOfReg; split <;> rename_i h <;> cases rex <;> simp at h
  · sail_run [h]; refine ⟨?_, rfl⟩; rw [show (n : Int) - 4 = (n - 4 : Nat) by omega]; unfold G; rfl
  · have : ¬ (4 ≤ n ∧ n ≤ 7) := by omega
    sail_run [this]; simp [G, slice_zero]
  · sail_run; simp [G, slice_zero])
theorem read8_ours {n : Nat} (R : Regs reg σ) (h : n < 16) : ∃ a, Operand.read 8 (.r (reg8 rex n) 8) = some a ∧ (Operand.r (reg8 rex n) 8).width = some 8 ∧ ∀ sym nx ld, a.eval sym nx reg ld = (byteOfReg σ rex n).setWidth 64 := by
  unfold reg8 byteOfReg; split
  · refine ⟨(E.reg (n + 12 - 16)).ext 8 8, by simp [Operand.read, show ¬ n + 12 < 16 by omega, show n + 12 < 20 by omega], by simp [Operand.width, show n + 12 < 20 by omega], fun _ _ _ => ?_⟩
    rw [show n + 12 - 16 = n - 4 by omega]; simp only [ours, R.g _ (show n - 4 < 16 by omega)]
  · exact ⟨(E.reg n).trunc 8, by simp [Operand.read, h], by simp [Operand.width, h, okWidth], fun _ _ _ => by simp (disch := omega) only [ours, R.g _ h, tr]⟩
@[sail_simp] theorem byteOfReg_set : byteOfReg (set σ decode_pos v) rex n = byteOfReg σ rex n := by simp only [byteOfReg, set_G]
theorem cmpByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x38#8 && (h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .cmp [.r (reg8 h.rex (h.rm bs h.k).n) 8, .r (reg8 h.rex (reg4 h.r (regF bs h.k))) 8]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ir⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  obtain ⟨isReg, n, m, fin⟩ := R
  cases ir
  obtain ⟨md, rfl, rfl, nb⟩ := rmo_reg hR
  dsimp only at hl L h1 fi A ⊢
  obtain ⟨a1, e1, w1, v1⟩ := read8_ours (rex := rex) hr (reg4_lt b ((bs.getD k 0#8).extractLsb' 0 3))
  obtain ⟨a2, e2, -, v2⟩ := read8_ours (rex := rex) hr (reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3))
  rw [sem_sI, show SMn.cmp = aluMn .ALU_CMP from rfl, sem_alu] at h1
  simp only [show (ALUOp.ALU_CMP == ALUOp.ALU_CMP) = true from rfl, binary, e1, e2, w1, flagsOnly, oneMem, Operand.mem?, loadOf, List.filter_cons, List.filter_nil, Option.isSome_none, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
    sail_simp, seval] at h1
  subst h1
  open_access
  sail_run [p, hc.long, md] using [sc, alu_spec, read8_spec]
  post_plain
  have hf := ‹Fl _ _ _ _ _ _ _ _›
  simp only [sail_simp] at hf
  exact Regs.alu hf (by sail_inv) (by simp [isW]) (v1 ..) (v2 ..) hr.cf

end SailX86
