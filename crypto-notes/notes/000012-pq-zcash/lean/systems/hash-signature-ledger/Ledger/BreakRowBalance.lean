import Ledger.NetBalance
/-! Balance of a form needs only the breaks of row 1. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_balance (an) (Y : WForm) : CleanOn 1 H (Y.callsV P H) → Ring P H an Y → Bal H Y :=
  liftR (C := fun H => Ring P H an Y → Bal H Y) (fun _ i r => r.bal hP i) fun _ a c r =>
    (WForm.locV a).bal.1 (c (((WForm.locV a).ring _).2 r))
end PrunedLedger.LedgerResults
