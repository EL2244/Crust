import RecursiveNode.BlockNodeCheck
import LedgerRules.BranchRecord
/-! Under the fixed row node: checkRow with cc off and the back end ckU at its port is AcceptedU's step. -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits List
theorem row_iff {Hs o L Lb s hd lb x y} {b : Branch W4} {C : List W4 → Bytes → Bool} (cc : b.cc = false) :
    checkRow Hs b o L Lb (fun st _ => C st) s hd lb x = .ok y ↔ checkNode b.par o Hs L Lb C s hd lb x = .ok y ∧ b.takes y.2.1 = true := by rw [checkRow_ok, Branch.port, cc]; rfl
variable (o : Ops W4) (P : Par) (Hs : Hist) (sch : Sched) (L : Nat → Lim) (Lb : LaneB W4) (cid : Nat → W4) (cut : Nat → Bytes → List W4 × Bytes) (g : Nat → Rgy) (Vf : Nat → Nat → Nat → Leaf.Dg → Bytes → Bool) (br : Nat → Branch W4)
/-- chains of THE node; br t = the record of the block on a chain of length t -/
inductive AcceptedUR : List (((W4 × W4) × W4) × Bytes × Bytes) → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → Prop
  | nil : AcceptedUR [] [] (genesis o P Hs, Lb.init)
  | cons {xs ch s x b s'} : AcceptedUR xs ch s → checkRow (Hs.re (sch s.1.n).2) (br s.1.n) o (L s.1.n) Lb
      (fun st _ => ckU o (br s.1.n).par (cid s.1.n) cut (g s.1.n) (Vf s.1.n) s.1.ancs x.2.2 st) s x.1 x.2.1 x.2.2 = .ok (s', b) → AcceptedUR (x :: xs) (b :: ch) s'
variable {o P Hs sch L Lb cid cut g Vf br}
theorem AcceptedUR.u (k : ∀ t, (br t).cc = false ∧ (br t).par = P.re (sch t).1) {xs ch s} (h : AcceptedUR o P Hs sch L Lb cid cut g Vf br xs ch s) : AcceptedU o P Hs sch L Lb cid cut g Vf xs ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih ((k _).2 ▸ ((row_iff (k _).1).1 a).1)
#print axioms AcceptedUR.u
end LedgerRules.RecursiveRows.RecursiveSoundness
