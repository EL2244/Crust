import SailX86.KLea
/-! # push, pop, call, ret, jmp, jcc -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem k_low8 (op : Byte) (hi : BitVec 5) (h : op.extractLsb' 3 5 = hi) : op = hi ++ 0#3 ∨ op = hi ++ 1#3 ∨ op = hi ++ 2#3 ∨ op = hi ++ 3#3 ∨ op = hi ++ 4#3 ∨ op = hi ++ 5#3 ∨ op = hi ++ 6#3 ∨ op = hi ++ 7#3 := by
  subst h; revert op; decide
set_option hygiene false in
macro "k_stack " a:term : tactic => `(tactic| (
  have g4 : s.reg 4 = G σ 4 := hr.g 4 (by decide)
  ours_simp [rsp, g4] at A
  ours_simp [rsp, g4]
  generalize ha : $a = a at *
  have c : Can T _ a _ := A
  simp only [Bool.false_eq_true, if_false, if_true] at c))
theorem pushReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.extractLsb' 3 5 == 0x0a#5 && bs.length == h.k) = true) :
    Executes bs [] (sI .push [.r (reg4 h.b (h.op.extractLsb' 0 3)) 64]) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, hl⟩ := ok
  k_open
  rcases k_low8 op _ ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w
  all_goals
    k_sem [pushWord]
    k_stack (G σ 4 - 8#64)
    sail_run [hc.long, p, ha] using [sc]
    post_store
    · exact bytes_one (by omega) (by val_simp [hr.g _ (reg4_lt ..)])
    · exact Regs.setG (by sail_inv) (by omega) rfl
theorem popReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.extractLsb' 3 5 == 0x0b#5 && bs.length == h.k) = true) :
    Executes bs [] (sI .pop [.r (reg4 h.b (h.op.extractLsb' 0 3)) 64]) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, hl⟩ := ok
  k_open
  rcases k_low8 op _ ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w
  all_goals
    k_sem []
    k_stack (G σ 4)
    sail_run [hc.long, p, ha] using [sc]
    post_plain
    exact Regs.setG (Regs.setG (by sail_inv) (by omega) rfl) (reg4_lt ..) (by val_simp [])
theorem retForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc3#8 && bs.length == h.k) = true) : Executes bs [] (sI .ret []) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  k_open
  rw [sem_sI] at h1; dsimp only [semRed] at h1; cases h1
  k_stack (G σ 4)
  sail_run [hc.long, p, ha] using [sc]
  intros; sail_closed
  refine ⟨by sail_inv, by sail_inv, by sail_inv, ?_, by sail_inv, fun _ _ => by simp only [sail_simp], by simp only [sail_simp, Option.getD_some]; val_simp [], by post_log⟩
  exact Regs.set (Regs.setG (by sail_inv) (by omega) rfl) (by decide +kernel)
theorem callForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xe8#8 && bs.length == h.k + 4) = true) :
    Executes bs [] (sI .call [.rel ((imm bs h.k 4).signExtend 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩ := ok
  k_open
  k_sem [pushWord, jumpTarget, Operand.target]
  k_stack (G σ 4 - 8#64)
  sail_run [hc.long, p, ha] using [sc]
  post_store
  · exact bytes_one (by omega) rfl
  · exact Regs.set (Regs.setG (by sail_inv) (by omega) rfl) (by decide +kernel)
theorem jmpForm (bs h) (H : hd bs = some h) (ok : (h.plain && (h.op == 0xeb#8 && bs.length == h.k + 1 || h.op == 0xe9#8 && bs.length == h.k + 4)) = true) :
    Executes bs [] (sI .jmp [.rel (relOf bs h.k (h.op == 0xeb#8))]) := by
  k_hd
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ := ok
  all_goals
    k_open
    k_sem [jumpTarget, Operand.target]
    ours_simp [relOf, seval]
    sail_run [hc.long, p] using [sc]
    post_plain
    sail_inv
set_option hygiene false in
macro "k_jcc" : tactic => `(tactic| (
  k_open
  k_sem [jumpTarget, Operand.target]
  ours_simp [k_holds hr c0 c1 c2]
  rcases bv1 (ccVal cc (get σ CF) (get σ ZF) (get σ SF) (get σ OF)) with v | v <;> k_cc <;> simp only [v, seval, show (0#64 : W) = 0 from rfl, show ¬ (1#64 : W) = 0 by decide, if_true, if_false] <;>
  sail_run [hc.long, p, o, v] using [sc] <;> post_plain <;> sail_inv))
theorem jccShort (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat / 16 == 7 && ccOk (h.op.toNat % 16) && bs.length == h.k + 1) = true) :
    Executes bs [] (sI (.jcc (ccOf (h.op.toNat % 16))) [.rel ((bs.getD h.k 0#8).signExtend 64)]) := by
  unfold ccOk at ok
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, c1, c2⟩, hl⟩ := ok
  obtain ⟨cc, hcc, c0⟩ : ∃ cc, op.toNat = 112 + cc ∧ cc < 16 := ⟨op.toNat % 16, by omega, by omega⟩
  rw [hcc, show (112 + cc) % 16 = cc by omega] at c1 c2 ⊢
  have o : op = BitVec.ofNat 8 (112 + cc) := BitVec.eq_of_toNat_eq (by rw [hcc]; simp; omega)
  k_jcc
theorem jccNear (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8).toNat / 16 == 8 && ccOk ((bs.getD h.k 0#8).toNat % 16) && bs.length == h.k + 5) = true) :
    Executes bs [] (sI (.jcc (ccOf ((bs.getD h.k 0#8).toNat % 16))) [.rel ((imm bs (h.k + 1) 4).signExtend 64)]) := by
  unfold ccOk at ok
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, c1, c2⟩, hl⟩ := ok
  obtain ⟨cc, hcc, c0⟩ : ∃ cc, (bs.getD k 0#8).toNat = 128 + cc ∧ cc < 16 := ⟨(bs.getD k 0#8).toNat % 16, by omega, by omega⟩
  rw [hcc, show (128 + cc) % 16 = cc by omega] at c1 c2 ⊢
  have o : bs.getD k 0#8 = BitVec.ofNat 8 (128 + cc) := BitVec.eq_of_toNat_eq (by rw [hcc]; simp; omega)
  k_jcc

end SailX86
