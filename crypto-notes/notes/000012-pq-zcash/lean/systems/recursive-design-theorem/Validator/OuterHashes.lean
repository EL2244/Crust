import Validator.NodeRun
import Validator.HeaderCalls
import Validator.StepUnits
/-! All that the ledger's proof hashes from an outer table: steps, units, caches, headers. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables List
attribute [-instance] shpBuilt
attribute [local instance] shpR
theorem h0 (_ : Nat) : (dial c0).next (dial c0) = true := by decide
abbrev I0R : Inst := I1 h0
/-- messages as calls; keyed steps both ways -/
def spellX (l : List (LedgerRules.Safe.Call W4)) : List Call := (spell c0 l).1 ++ (l.filter (·.1 = 1044)).map (stepC ·.2)
variable (F : Fl) (A : Adv) (i : Nat)
variable (w : Asg)
/-- cal without the inner rows -/
def cal0 : List (LedgerRules.Safe.Call W4) := let c := dial c0; let o := I0R.x.o; let v := wit (A.e.g 1).2 decW w; let q := gq A.e 1 w
  if i = 1 then opnL o (wit (A.e.op 1).2 decW w) 1040 :: (1040, v.w 1 :: pws (LedgerRules.ChainCircuits.val o) v) :: (1040, wordsQuad (LedgerRules.ChainCircuits.val o) q.1 q.2) :: hsL o c.P v false 65
  else if i = 5 then [] else if i < 5 ∨ i = 10 then calC c A.e I0R (fun _ _ => 0) i w else calP c A.d I0R.o (fun _ _ => 0) i w
def msgsN : List (LedgerRules.Safe.Call W4) := (DerivationTables.stp (dial c0) (A.fs F) I0R (i, w)).flatMap (stM h0) ++ cal0 A i w
def headsN : List (Nat × Asg) := FrameRows.heads2 [(ob (dial c0) F.b A.d.f true (i, w), kn i, [])]
def moreN (_ : W) (F : Fl) (A : Adv) (i : Nat) (v : Nat → U) : List Call := let w := NodeTexts.nar A i (tabA i v); spellX (msgsN F A i w) ++ (headsN F A i w).flatMap fun x => hdC x.1 x.2
end ReadStatement
