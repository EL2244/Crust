import Ledger.ToyRuns
import Ledger.PrunedValidator
/-! Non-vacuity, checked by the kernel: the premises hold together on a clean list. -/
namespace PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
inductive BT | nil | node (l : BT) (v : Nat) (c : Call) (r : BT)
def BT.add (v : Nat) (c : Call) : BT → BT
  | .nil => .node .nil v c .nil
  | .node l w d r => if v < w then .node (l.add v c) w d r else if w < v then .node l w d (r.add v c) else .node l w d r
def BT.get (v : Nat) : BT → Option Call
  | .nil => none
  | .node l w d r => if v < w then l.get v else if w < v then r.get v else some d
theorem clean_of {H} {D : List Call} (h : D.all fun c => c.val H != 0 &&
    (D.foldl (fun t c => t.add (c.val H) c) BT.nil).get (c.val H) == some c) : Clean H D := by
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun c hc c' hc' e => Option.some.inj ((h c hc).2.symm.trans (e ▸ (h c' hc').2)), fun c hc => (h c hc).1⟩
/-- evaluates in the kernel, conjunct by conjunct; a clean list goes through the search tree -/
syntax "kernel_run" : tactic
macro_rules | `(tactic| kernel_run) => `(tactic| first
  | decide +kernel | (with_reducible refine clean_of ?_; decide +kernel) | (refine ⟨?_, ?_⟩ <;> kernel_run))
def runs := [rn 1001 q0 1, rn 1001 q1 2]
def os : List Own := [(A.full H 0 n30, A.avk, A.β 0), (A.full H 1 n20, A.avk, A.β 1), (A.full H 0 n5, A.avk, A.β 0)]
theorem honest : Honest P H S c2 runs os := by unfold Honest Full.Of; decide +kernel
theorem due : Wd P H c1 ∧ q1.Ok P H A ∧ Due P H A q1 (plan P H A q1 2 id [9]) c1.pub 6 1 := by decide +kernel
theorem clean : Clean H (calls P H c2 ++ runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H (epochs P c2)) ++
    planCalls P H A q1 2 [9] (psig P H S A (sigKey H 1001) q1 2 [9]) c1.pub 6 1) := clean_of (by decide +kernel)
/-- the pruned validator, run from the empty chain, reaches the summary and refuses a replay -/
theorem pruned : c2.pub.foldl (step P H) (summary P H []) = summary P H c2.pub ∧
    check P H (fun _ => True) (fun _ => True) (summary P H c1.pub) [Y1.toForm] ∧
    ¬ check P H (fun _ => True) (fun _ => True) (summary P H c2.pub) [Y1.toForm] := by decide +kernel
end PrunedLedger.ToySizeRuns
