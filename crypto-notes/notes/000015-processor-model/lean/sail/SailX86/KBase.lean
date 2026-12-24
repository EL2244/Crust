import SailX86.Vec
/-! # Bytes and words of registers, conditions -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
@[sail_spec] theorem k_rg16 (h : Total σ) : read_gpr (os := 16) n σ = .ok ((G σ n).setWidth 16) σ := WP.eq (by sail_run; simp [G, slice_zero])
@[sail_spec] theorem k_rg8 {rex : Bool} {n : Nat} (h : Total σ) (c : rex = true ∨ n < 4) : read_gpr_ref (os := 8) ⟨n, rex⟩ σ = .ok ((G σ n).setWidth 8) σ := WP.eq (by
  rcases c with rfl | c
  · sail_run; simp [G, slice_zero]
  · have : ¬ 4 ≤ n := by omega
    cases rex <;> sail_run [this] <;> simp [G, slice_zero])
theorem k_n16 (a b) : ¬ 16 ≤ reg4 a b := Nat.not_le.2 (reg4_lt ..)
set_option hygiene false in
macro "k_hd" : tactic => `(tactic| (
  obtain ⟨o66, f2, f3, rex, w, r, x, b, op, k⟩ := h
  simp only [Hd.plain, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
  first | simp only [Hd.rm, Hd.os, regF] at * | dsimp only at * | skip))
set_option hygiene false in
macro "k_open" : tactic => `(tactic| (open_exec; obtain ⟨sc, kl, kp⟩ := scan_spec H hs code p; dsimp only at sc kl kp))
set_option hygiene false in
macro "k_sem" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (rw [sem_sI] at h1; x86_sem [Rm.op, reg4_lt, k_n16, $ls,*] at h1; subst h1))

def ccVal (n : Nat) (c z s o : BitVec 1) : BitVec 1 := [o, ~~~o, c, ~~~c, z, ~~~z, c ||| z, ~~~c &&& ~~~z, s, ~~~s, 0#1, 0#1, s ^^^ o, ~~~(s ^^^ o), z ||| (s ^^^ o), ~~~z &&& ~~~(s ^^^ o)].getD n 0#1
def ccAt (n : Nat) (σ : St) : BitVec 1 := ccVal n (get σ CF) (get σ ZF) (get σ SF) (get σ OF)
theorem k_cases {n : Nat} (h : n < 16) (a : n ≠ 10) (b : n ≠ 11) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
@[sail_spec] theorem k_cc {n : Nat} (t : Total σ) (h : n < 16) (a : n ≠ 10) (b : n ≠ 11) : eval_cc n σ = .ok (ccVal n (get σ CF) (get σ ZF) (get σ SF) (get σ OF)) σ := by
  refine WP.eq ?_
  sail_run
  refine ⟨?_, rfl⟩
  generalize (get σ CF : BitVec 1) = c; generalize (get σ ZF : BitVec 1) = z; generalize (get σ SF : BitVec 1) = s; generalize (get σ OF : BitVec 1) = o; generalize (get σ PF : BitVec 1) = q
  revert n c z s o q; decide +kernel
theorem k_holds {n : Nat} (R : Regs reg σ) (h : n < 16) (a : n ≠ 10) (b : n ≠ 11) :
    (ccOf n).holds.eval sym nx reg ld = (ccVal n (get σ CF) (get σ ZF) (get σ SF) (get σ OF)).setWidth 64 := by
  have e : ∀ c z s o : BitVec 1, ∀ n < 16, n ≠ 10 → n ≠ 11 → (ccOf n).holds.eval (fun _ => 0) 0
      (fun l => (if l = Loc.cf then c else if l = Loc.zf then z else if l = Loc.sf then s else o).setWidth 64) (fun _ => 0) = (ccVal n c z s o).setWidth 64 := by decide +kernel
  rw [← e _ _ _ _ n h a b]
  rcases k_cases h a b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ccOf, List.getD_cons_zero, List.getD_cons_succ, CC.holds, X86.flagNot, ours, R.cf, R.zf, R.sf, R.of] <;> rfl

end SailX86
