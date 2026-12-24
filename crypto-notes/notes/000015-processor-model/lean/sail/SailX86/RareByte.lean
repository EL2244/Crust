import SailX86.AluInc
import SailX86.KBase
/-! # Operations on bytes -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
def low8 (x : W) (v : BitVec 8) : W := x >>> 8 <<< 8 ||| v.setWidth 64
@[sail_spec] theorem wg8 {rex : Bool} {n : Nat} {v : BitVec 8} (h : Total σ) (c : rex = true ∨ n < 4) : write_gpr_ref (os := 8) ⟨n, rex⟩ v σ = .ok () (setG σ n (low8 (G σ n) v)) := WP.eq (by
  have e (x : W) : BitVec.updateSubrange' x 0 8 v = low8 x v := by
    ext i hi; simp only [low8, ← BitVec.getLsbD_eq_getElem, getLsbD_update, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have := BitVec.getLsbD_of_ge v i
    by_cases a : i < 8 <;> simp [a, hi, -BitVec.getLsbD_eq_getElem]
    · rw [this (by omega), show 8 + (i - 8) = i by omega]; simp [-BitVec.getLsbD_eq_getElem]
  have : rex = true ∨ ¬ 4 ≤ n := c.imp id Nat.not_le.2
  rcases this with rfl | this
  · sail_run; refine ⟨rfl, ?_⟩; rw [← e]; unfold setG G; rfl
  · cases rex <;> sail_run [this] <;> refine ⟨rfl, ?_⟩ <;> rw [← e] <;> unfold setG G <;> rfl)
theorem Regs.alu8 {x y : BitVec 8} {a b : E} {af pf c cf of sf zf : BitVec 1} {d : Nat} {v g : W} (h : Fl o x y c cf of sf zf) (R : Regs reg σ) (ea : a.eval sym nx reg ld = x.setWidth 64)
    (eb : b.eval sym nx reg ld = y.setWidth 64) (ec : reg Loc.cf = c.setWidth 64) (hd : d < 16) (hv : v = reg d >>> 8 <<< 8 ||| tr 8 ((aluF o 8 a b).1.eval sym nx reg ld)) (hg : reg d = g) :
    Regs (setAll (upd reg d v) ((aluF o 8 a b).2.map fun p => (p.1, p.2.eval sym nx reg ld)))
      (SailX86.setG (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf) d (low8 g (aluV o x y c))) := by
  have hw : isW 8 := by simp [isW]
  rw [upd_last hd _ (by rw [alu_flags h hw ea eb ec]; simp [loc_c])]
  exact (Regs.alu h R hw ea eb ec).setG hd (by rw [hv, tr, alu_val hw ea eb ec, hg]; rfl)
theorem aluImmByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0x80#8 && !(h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin + 1) = true) :
    Executes bs [] (sI (aluMn (group1_op (regF bs h.k).toNat)) [(h.rm bs h.k).op 8, .imm ((bs.getD (h.rm bs h.k).fin 0#8).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : group1_op ((bs.getD k 0#8).extractLsb' 3 3).toNat = o at *
  k_open
  rm_cases <;> cases hm'
  cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done
theorem aluByteReg (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat < 64 && h.op.toNat % 8 == 0 && !(h.rm bs h.k).isReg && (h.rex || reg4 h.r (regF bs h.k) < 4) && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI (aluMn (opcode_to_alu h.op.toNat)) [(h.rm bs h.k).op 8, .r (reg4 h.r (regF bs h.k)) 8]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, hm'⟩, h8⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : opcode_to_alu op.toNat = o at *
  k_open
  have o3 : Int.tmod op.toNat 8 = 0 := by rw [show Int.tmod op.toNat 8 = (op.toNat % 8 : Nat) from rfl, o2]; rfl
  rm_cases <;> cases hm'
  cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, o3, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
    alu_done
theorem aluRegByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op.toNat < 64 && h.op.toNat % 8 == 2 && !(h.rm bs h.k).isReg && (h.rex || reg4 h.r (regF bs h.k) < 4) && bs.length == (h.rm bs h.k).fin) = true) :
    Executes bs [] (sI (aluMn (opcode_to_alu h.op.toNat)) [.r (reg4 h.r (regF bs h.k)) 8, (h.rm bs h.k).op 8]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, o1⟩, o2⟩, hm'⟩, h8⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  generalize ho : opcode_to_alu op.toNat = o at *
  k_open
  have o3 : Int.tmod op.toNat 8 = 2 := by rw [show Int.tmod op.toNat 8 = (op.toNat % 8 : Nat) from rfl, o2]; rfl
  rm_cases <;> cases hm'
  cases hcmp : o == .ALU_CMP
  all_goals
    alu_sem
    open_access
    sail_run [hc.long, o3, ho] using [sc] until [fetch_modrm, fetch_modrm_raw]
    run_rm [hcmp, ho] using [alu_spec]
  · post_plain
    have hf := ‹Fl _ _ _ _ _ _ _ _›
    (try simp only [sail_simp] at hf); (try simp only [sail_simp])
    have hw : isW 8 := by simp [isW]
    refine Regs.alu8 hf (by sail_inv) (by alu_in) (by alu_in) hr.cf (reg4_lt ..) ?_ (hr.g _ (reg4_lt ..))
    with_reducible rfl
  · alu_done
theorem decByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xfe#8 && (h.rm bs h.k).isReg && regF bs h.k == 1#3 && (h.rex || (h.rm bs h.k).n < 4) && bs.length == h.k + 1) = true) :
    Executes bs [] (sI .dec [.r (h.rm bs h.k).n 8]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, dg⟩, h8⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  un_sem [sem_dec]
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm_raw]
  run_rm [dg] using [dec_spec]
  have hf := ‹Fl3 _ _ _ _ _›
  try simp only [sail_simp] at hf
  post_plain
  simp only [sail_simp]
  have hw : isW 8 := by simp [isW]
  rw [upd_last (reg4_lt ..) _ (by rw [(step_flags hf hw (by alu_in)).1]; simp [loc_c])]
  refine Regs.setG (Regs.step hf (by sail_inv) hw (by alu_in)) (reg4_lt ..) ?_
  rw [hr.g _ (reg4_lt ..), tr, (step_flags hf hw (by alu_in)).2]; rfl
theorem movImmByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xc6#8 && !(h.rm bs h.k).isReg && regF bs h.k == 0#3 && bs.length == (h.rm bs h.k).fin + 1) = true) :
    Executes bs [] (sI .mov [(h.rm bs h.k).op 8, .imm ((bs.getD (h.rm bs h.k).fin 0#8).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  k_sem []
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm_raw]
  run_rm [dg]
  post_store
  · exact bytes_one (by omega) (by val_simp [])
  · sail_inv
theorem testByte (bs h) (H : hd bs = some h) (ok : (h.plain && h.op == 0xf6#8 && !(h.rm bs h.k).isReg && regF bs h.k == 0#3 && bs.length == (h.rm bs h.k).fin + 1) = true) :
    Executes bs [] (sI .test [(h.rm bs h.k).op 8, .imm ((bs.getD (h.rm bs h.k).fin 0#8).setWidth 64)]) := by
  k_hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm'⟩, dg⟩, hl⟩ := ok
  generalize hR : rmo x b bs k 1 = R at *
  k_open
  rm_cases <;> cases hm'
  un_sem [sem_test]
  open_access
  sail_run [hc.long] using [sc] until [fetch_modrm_raw]
  run_rm [dg] using [logic_spec]
  post_plain; alu_regs

end SailX86
