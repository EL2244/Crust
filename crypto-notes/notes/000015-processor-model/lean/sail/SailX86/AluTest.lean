import SailX86.AluMac
/-! # test, neg -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem sem_test (d s) : semS .test [d, s] = binary d s false (aluF .ALU_AND) := rfl
theorem logic_spec {x y : BitVec w} (t : Total σ) (hw : isW w)
    (q : ∀ cf of af sf zf pf, Fl .ALU_AND x y (get σ CF) cf of sf zf → Q () (set (set (set (set (set (set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf)) : WP (update_flags_logic (x &&& y)) σ Q F := by
  sail_run using [szp_spec]; intro _ _ _ h; exact q 0#1 0#1 _ _ _ _ ⟨rfl, rfl, h⟩
set_option hygiene false in
macro "un_sem" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rw [sem_sI] at h1
  simp only [$ls,*, binary, unary, Operand.width, Operand.read, assign, flagsOnly, oneMem, Operand.mem?, loadOf, setReg, okWidth, Rm.op, reg4_lt, not16,
    List.filter_cons, List.filter_nil, Option.isSome_none, Option.isSome_some, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Option.pure_def,
    Bool.not_true, Bool.not_false, sail_simp, seval] at h1
  subst h1))
theorem testRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x85#8 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .test [(h.rm bs h.k).op h.os, .r (reg4 h.r (regF bs h.k)) h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w
  all_goals
    un_sem [sem_test]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm]
    run_rm [] using [logic_spec]
    post_plain; alu_regs
theorem testImm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xf7#8 && regF bs h.k == 0#3 && bs.length == (h.rm bs h.k).fin + 4) = true) :
    Executes bs [] (sI .test [(h.rm bs h.k).op h.os, immOf h.os ((imm bs (h.rm bs h.k).fin 4).signExtend 64)]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w
  all_goals
    un_sem [sem_test]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg] using [logic_spec]
    post_plain; alu_regs
theorem testAcc (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xa9#8 && bs.length == h.k + 4) = true) :
    Executes bs [] (sI .test [.r 0 h.os, immOf h.os ((imm bs h.k 4).signExtend 64)]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  open_exec
  have sc := (scan_spec H hs code p).1
  cases w
  all_goals
    un_sem [sem_test]
    open_access
    sail_run [hc.long, p] using [sc, logic_spec]
    post_plain; alu_regs
theorem sem_neg (d) : semS .neg [d] = unary d fun w a => aluF .ALU_SUB w (.c 0) a := rfl
theorem sub_spec {x y : BitVec w} (t : Total σ) (hw : isW w) (e : r = x - y)
    (q : ∀ cf of af sf zf pf, Fl .ALU_SUB x y (get σ CF) cf of sf zf → Q () (set (set (set (set (set (set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf)) : WP (update_flags_sub r x y) σ Q F := by
  subst e
  rcases hw with rfl | rfl | rfl <;> sail_run using [szp_spec] <;> intro _ _ _ h <;> refine q _ _ _ _ _ _ ⟨?_, ?_, h⟩ <;> al_flag
theorem negRm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xf7#8 && regF bs h.k == 3#3 && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .neg [(h.rm bs h.k).op h.os]) := by
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, dg⟩, hl⟩ := ok
  simp only [Hd.rm, Hd.os, regF, immOf] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have sc := (scan_spec H hs code p).1
  rm_cases <;> cases w
  all_goals
    un_sem [sem_neg]
    open_access
    sail_run [hc.long] using [sc] until [fetch_modrm_raw]
    run_rm [dg] using [sub_spec]
    alu_done


end SailX86
