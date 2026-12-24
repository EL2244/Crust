import SailX86.AluBase
/-! # Tactics for the operations -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

/-- a constant as the parser writes it: sign extended, cut to the width -/
theorem al_sxn (x : BitVec (8 * 4)) : (x.signExtend 64).setWidth 32 = x := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi, show i < 64 by omega]
theorem not16 (a b) : ¬ 16 ≤ reg4 a b := Nat.not_le.2 (reg4_lt ..)
set_option hygiene false in
macro "alu_sem" : tactic => `(tactic| (
  rw [sem_sI, sem_alu] at h1
  simp only [hcmp, binary, Operand.width, Operand.read, assign, flagsOnly, oneMem, Operand.mem?, loadOf, setReg, okWidth, Rm.op, reg4_lt, not16,
    List.filter_cons, List.filter_nil, Option.isSome_none, Option.isSome_some, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Option.pure_def,
    Bool.not_true, Bool.not_false, sail_simp, seval] at h1
  subst h1))
set_option hygiene false in
macro "alu_in" : tactic => `(tactic| first | with_reducible rfl | (ours_simp [hr.g, hr.g 0 (by decide), tr]; first | done | val_simp [al_sxn]))
macro_rules | `(tactic| sail_side) => `(tactic| (simp only [isW]; decide))
theorem Regs.fl4 {cf of af sf zf pf : BitVec 1} (R : Regs reg σ) :
    Regs (upd (upd (upd (upd reg Loc.cf (cf.setWidth 64)) Loc.of (of.setWidth 64)) Loc.zf (zf.setWidth 64)) Loc.sf (sf.setWidth 64))
      (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf) := by
  rw [upd_comm (a := Loc.zf) (by decide)]
  exact ((((((R.setCF rfl).setOF rfl).set (by decide +kernel)).setSF rfl).setZF rfl).set (by decide +kernel))
theorem upd_last {d : Nat} (h : d < 16) (l : List (Loc × W)) (hl : ∀ p ∈ l, 16 ≤ p.1) : setAll (upd reg d v) l = upd (setAll reg l) d v := by
  induction l generalizing reg with
  | nil => rfl
  | cons p r ih =>
    have := hl p (.head _)
    rw [setAll_cons, setAll_cons, upd_comm (fun (e : @Eq Nat _ _) => by dsimp only [Loc] at *; omega), ih fun q a => hl q (.tail _ a)]
section
variable {w : Nat} {x y : BitVec w} {a b : E} {af pf c cf of sf zf : BitVec 1}
theorem Regs.alu (h : Fl o x y c cf of sf zf) (R : Regs reg σ) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) (eb : b.eval sym nx reg ld = y.setWidth 64) (ec : reg Loc.cf = c.setWidth 64) :
    Regs (setAll reg ((aluF o w a b).2.map fun p => (p.1, p.2.eval sym nx reg ld)))
      (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf) := by
  rw [alu_flags h hw ea eb ec]; exact R.fl4
theorem Regs.aluG {d : Nat} {v v' : W} (h : Fl o x y c cf of sf zf) (R : Regs reg σ) (hw : isW w) (ea : a.eval sym nx reg ld = x.setWidth 64) (eb : b.eval sym nx reg ld = y.setWidth 64)
    (ec : reg Loc.cf = c.setWidth 64) (hd : d < 16) (hv : v = tr w ((aluF o w a b).1.eval sym nx reg ld)) (hv' : v' = (aluV o x y c).setWidth 64) :
    Regs (setAll (upd reg d v) ((aluF o w a b).2.map fun p => (p.1, p.2.eval sym nx reg ld)))
      (SailX86.setG (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set (SailX86.set σ CF cf) OF of) AF af) SF sf) ZF zf) PF pf) d v') := by
  rw [upd_last hd _ (by rw [alu_flags h hw ea eb ec]; simp [loc_c])]
  exact (Regs.alu h R hw ea eb ec).setG hd (by rw [hv, hv', tr, alu_val hw ea eb ec])
end
set_option hygiene false in
/-- the registers behind an operation -/
macro "alu_regs" : tactic => `(tactic| (
  have hf := ‹Fl _ _ _ _ _ _ _ _›
  (try simp only [sail_simp] at hf); (try simp only [sail_simp])
  first
  | refine Regs.aluG hf ?_ ?_ ?_ ?_ hr.cf (by first | exact reg4_lt .. | decide) (by first | exact tr64.symm | with_reducible rfl) (by first | with_reducible rfl | exact (BitVec.setWidth_eq _).symm)
  | refine Regs.alu hf ?_ ?_ ?_ ?_ hr.cf
  | refine Regs.stored (Regs.alu hf ?_ ?_ ?_ ?_ hr.cf)
  · sail_inv
  · simp [isW]
  · alu_in
  · alu_in))
set_option hygiene false in
/-- the end of an operation, on a register or on memory -/
macro "alu_done" : tactic => `(tactic| first
  | (post_plain; alu_regs)
  | (post_store
     · have hf := ‹Fl _ _ _ _ _ _ _ _›
       (try simp only [sail_simp] at hf); (try simp only [sail_simp])
       refine bytes_one (by omega) (Eq.trans (alu_val ?_ ?_ ?_ hr.cf) (BitVec.setWidth_eq _).symm)
       · simp [isW]
       · alu_in
       · alu_in
     · alu_regs))
end SailX86
