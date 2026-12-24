import Ledger.ActionMatching
/-! Approval needs only the breaks of row 5. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
/-- ApprovalSameTx less its clause on s, which needs the tag pad -/
theorem row_approval_same_tx (an an') (X Y : WForm) : CleanOn 5 H (X.callsV P H ++ Y.callsV P H) →
    Ring P H an X → Ring P H an' Y → X.eff.tx H = Y.eff.tx H → X.eff = Y.eff ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
    (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
    (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧ ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb :=
  liftR (C := fun H => Ring P H an X → Ring P H an' Y → X.eff.tx H = Y.eff.tx H → X.eff = Y.eff ∧ X.ins = Y.ins ∧ X.outs H = Y.outs H ∧
    (∀ (i : Nat) a, X.acts[i]? = some a → ¬ a.isSpend → X.pairs[i]? = Y.pairs[i]?) ∧
    (X.last.κs = Y.last.κs ∧ X.last.w = Y.last.w ∧ X.last.cap = Y.last.cap) ∧ ∀ j < X.eff.c, (X.v j).eb = (Y.v j).eb)
    (fun _ i => same_tx hP i an an' X Y) fun _ a c => by
      have f := WForm.locV (ag_append.1 a).1; have g := WForm.locV (ag_append.1 a).2
      rwa [f.ring, g.ring, f.tx, g.tx, f.outs, g.outs] at c
theorem row_approval_owner (an) (Y : WForm) (runs : List (Run Nat)) (avk β N f f' j) :
    CleanOn 5 H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ Own.calls H (N, avk, β) [f] ++
      (Y.v j).ins.flatMap (·.calls H [f'])) →
      (ApprovalOwner P H S an Y runs avk β N f f' j) :=
  liftR (C := (ApprovalOwner P · S an Y runs avk β N f f' j)) (fun _ i => approval_owner hP i an Y runs avk β N f f' j) fun _ a => loc_approval_owner a
theorem row_approval_truth (an) (Y : WForm) (R : Run Nat) :
    CleanOn 5 H (Y.callsV P H ++ R.calls P H) →
      (ApprovalTruth P H an Y R) :=
  liftR (C := (ApprovalTruth P · an Y R)) (fun _ i => approval_truth hP i an Y R) fun _ a => loc_approval_truth a
theorem row_approval_runs (an) (Y : WForm) (R R' : Run Nat) :
    CleanOn 5 H (Y.callsV P H ++ R.calls P H ++ R'.calls P H) →
      (ApprovalRuns P H an Y R R') :=
  liftR (C := (ApprovalRuns P · an Y R R')) (fun _ i => approval_runs hP i an Y R R') fun _ a => loc_approval_runs a
theorem row_approval_gaps (an) (Y : WForm) (Rs : List (Run Nat)) :
    CleanOn 5 H (Y.callsV P H ++ Rs.flatMap (·.calls P H)) →
      (ApprovalGaps P H an Y Rs) :=
  liftR (C := (ApprovalGaps P · an Y Rs)) (fun _ i => approval_all_runs hP i an Y Rs) fun _ a => loc_approval_gaps a
end PrunedLedger.LedgerResults
