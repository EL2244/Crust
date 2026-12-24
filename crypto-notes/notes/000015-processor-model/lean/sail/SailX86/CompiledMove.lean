import SailX86.KSse
import SailX86.KJump
import SailX86.MvBase
import SailX86.BShift
import SailX86.AluInc
/-! # setcc, call by a register, stores of 16 bits, movq, movdqu -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem movqFrom (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6e#8 && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (vI .movq [.v (reg4 h.r (regF bs (h.k + 1))) 128, .r (h.rm bs (h.k + 1)).n 64]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, o⟩, rg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  k_open
  vec_sem [Vec.movScalar, Vec.scalar, reg4_lt, mv_max, E.trunc, and_self] at h1; subst h1
  ours_simp
  sail_run [hc.long, p, o, md] using [sc]
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) (by val_simp [hr.g _ (reg4_lt ..)]) ?_
  ext i hi; simp [Vec.zero, ours, ← BitVec.getLsbD_eq_getElem]
theorem movdquLoad (bs h) (H : hd bs = some h) (ok : (!h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x6f#8 && !(h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI .movdqu [.v (reg4 h.r (regF bs (h.k + 1))) 128, .mem (h.rm bs (h.k + 1)).m]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.sseMove, nb] at h1; subst h1
  open_access
  sail_run [hc.long, p, o, md] using [sc] until [modrm_rm]
  run_rm []
  post_plain
  refine Regs.setLow hr (by sail_inv) (reg4_lt32 ..) ?_ ?_ <;> simp (disch := omega) only [Vec.lane, nb, Bool.false_eq_true, if_false, ours, slice_wide]
theorem movdquStore (bs h) (H : hd bs = some h) (ok : (!h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x7f#8 && !(h.rm bs (h.k + 1)).isReg && bs.length == (h.rm bs (h.k + 1)).fin) = true) :
    Executes bs [] (vI .movdqu [.mem (h.rm bs (h.k + 1)).m, .v (reg4 h.r (regF bs (h.k + 1))) 128]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, o⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  k_open
  rm_cases <;> cases hm'
  vec_sem [Vec.sseMove, nb] at h1; subst h1
  simp only [out, touch, addrOf, loaded, mv_ne] at A ⊢
  open_access
  sail_run [hc.long, p, o, md] using [sc] until [modrm_rm]
  run_rm []
  post_store
  · rw [List.map_map]; exact mv_words (fun i hi => by simp (disch := omega) only [Function.comp, Vec.pack, if_true, Vec.lane, ours, hr.z _ (reg4_lt32 ..), slice_wide]) (by omega)
  · sail_inv
theorem movWord (bs h) (H : hd bs = some h) (ok : (h.o66 && !h.f2 && !h.f3 && !h.w && h.op == 0x89#8 && !(h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI .mov [(h.rm bs h.k).op 16, .r (reg4 h.r (regF bs h.k)) 16]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  k_sem []
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm]
  run_rm []
  post_store
  · exact bytes_one (by omega) (by val_simp [hr.g _ (reg4_lt ..)])
  · sail_inv
theorem callReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xff#8 && (h.rm bs h.k).isReg && regF bs h.k == 2#3 && bs.length == h.k + 1) = true) :
    Executes bs [] (sI .call [.r (h.rm bs h.k).n 64]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rg⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  reg_rm
  k_open
  k_sem [pushWord, jumpTarget]
  k_stack (G σ 4 - 8#64)
  rw [hr.g _ (reg4_lt ..)]
  sail_run [hc.long, p, ha, md, dg] using [sc]
  post_store
  · exact bytes_one (by omega) rfl
  · exact Regs.set (Regs.setG (by sail_inv) (by omega) rfl) (by decide +kernel)
/-- a byte written to a register -/
def withByte (σ : St) (rex : Bool) (n : Nat) (v : BitVec 8) : St :=
  if !rex ∧ 4 ≤ n ∧ n ≤ 7 then setG σ (n - 4) (BitVec.updateSubrange' (G σ (n - 4)) 8 8 v) else setG σ n (BitVec.updateSubrange' (G σ n) 0 8 v)
theorem write8_spec {n : Nat} {v : BitVec 8} (t : Total σ) : write_gpr_ref (os := 8) ⟨n, rex⟩ v σ = .ok () (withByte σ rex n v) := WP.eq (by
  unfold withByte; split <;> rename_i h <;> cases rex <;> simp at h
  · sail_run [h]; refine ⟨rfl, ?_⟩; rw [show (n : Int) - 4 = (n - 4 : Nat) by omega]; unfold G setG; rfl
  · have : ¬ (4 ≤ n ∧ n ≤ 7) := by omega
    sail_run [this]; refine ⟨rfl, ?_⟩; unfold G setG; rfl
  · sail_run; refine ⟨rfl, ?_⟩; unfold G setG; rfl)
theorem byte_hi (a : W) (v : BitVec 8) : a &&& ~~~0xff00#64 ||| v.setWidth 64 <<< 8 = BitVec.updateSubrange' a 8 8 v := by
  ext i hi
  have m : ∀ i < 64, (0xff00#64).getLsbD i = (decide (8 ≤ i) && decide (i < 16)) := by decide
  have := BitVec.getLsbD_of_ge v (i - 8)
  simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, m i hi]; grind
theorem byte_lo (a : W) (v : BitVec 8) : (a >>> 8) <<< 8 ||| v.setWidth 64 = BitVec.updateSubrange' a 0 8 v := by
  ext i hi
  have := BitVec.getLsbD_of_ge v i
  simp only [← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]; grind
theorem Regs.withByte {n : Nat} {e : E} {v : BitVec 8} (R0 : Regs reg σ) (h : n < 16) (ev : (e.eval sym nx reg ld).setWidth 8 = v) :
    Regs (upd reg (setReg (reg8 rex n) 8 e).1 ((setReg (reg8 rex n) 8 e).2.eval sym nx reg ld)) (withByte σ rex n v) := by
  unfold reg8 SailX86.withByte; split
  · rw [setReg, if_pos (by omega), show n + 12 - 16 = n - 4 by omega]
    exact R0.setG (by omega) (by simp (disch := omega) only [ours, tr, ev, R0.g _ (show n - 4 < 16 by omega)]; exact byte_hi ..)
  · rw [setReg, if_neg (by omega), if_pos (by omega)]
    exact R0.setG h (by simp (disch := omega) only [ours, tr, ev, R0.g _ h]; exact byte_lo ..)
theorem setForm (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x0f#8 && (bs.getD h.k 0#8).toNat / 16 == 9 && ccOk ((bs.getD h.k 0#8).toNat % 16) && (h.rm bs (h.k + 1)).isReg && bs.length == h.k + 2) = true) :
    Executes bs [] (sI (.set (ccOf ((bs.getD h.k 0#8).toNat % 16))) [.r (reg8 h.rex (h.rm bs (h.k + 1)).n) 8]) := by
  unfold ccOk at ok
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, c1, c2⟩, rg⟩, hl⟩ := ok
  generalize hR : rmo x b bs (k + 1) 1 = R at *
  reg_rm
  obtain ⟨cc, hcc, c0⟩ : ∃ cc, (bs.getD k 0#8).toNat = 144 + cc ∧ cc < 16 := ⟨(bs.getD k 0#8).toNat % 16, by omega, by omega⟩
  rw [hcc, show (144 + cc) % 16 = cc by omega] at c1 c2 ⊢
  have o : bs.getD k 0#8 = BitVec.ofNat 8 (144 + cc) := BitVec.eq_of_toNat_eq (by rw [hcc]; simp; omega)
  k_open
  obtain ⟨-, -, w1, -⟩ := read8_ours (rex := rex) hr (reg4_lt b ((bs.getD (k + 1) 0#8).extractLsb' 0 3))
  rw [sem_sI] at h1; dsimp only [semRed] at h1
  simp only [w1, assign, oneMem, Operand.mem?, loadOf, List.filter_cons, List.filter_nil, Option.isSome_none, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, sail_simp, seval] at h1
  subst h1
  ours_simp
  k_cc
  all_goals
    sail_run [hc.long, p, o, md] using [sc] until [write_gpr_ref]
    refine .of_eq (write8_spec (by sail_inv)) ?_
    have R1 := fun pos => Regs.withByte (σ := set σ decode_pos pos) (sym := sym) (nx := s.rip + BitVec.ofNat 64 (k + 2)) (ld := fun _ => 0) (rex := rex) (hr.set (by decide +kernel))
      (reg4_lt b ((bs.getD (k + 1) 0#8).extractLsb' 0 3)) (congrArg (·.setWidth 8) (k_holds hr c0 c1 c2))
    simp only [set_set]
    unfold withByte at *
    split <;> rename_i e <;> simp only [e, if_true, if_false] at R1 <;> sail_run <;> post_plain <;> simpa only [sail_simp, BitVec.setWidth_setWidth_of_le, Nat.reduceLeDiff] using R1 _

end SailX86
