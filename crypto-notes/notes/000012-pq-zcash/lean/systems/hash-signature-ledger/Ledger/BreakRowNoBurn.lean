import Ledger.NoBurnRow
/-! Nullifier claims need only the breaks of row 4. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_distinct_nullifiers (ch) (N N' : Full Nat) (f f') :
    CleanOn 4 H (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']) →
      (DistinctNullifiers P H ch N N' f f') :=
  liftR (C := (DistinctNullifiers P · ch N N' f f')) (fun _ i => distinct_nullifiers hP i ch N N' f f') fun _ a => loc_distinct_nullifiers a
theorem row_nullifier_needs_spend (ch) (N : Full Nat) (f) : CleanOn 4 H (callsV P H ch ++ N.calls H [f]) →
      (NullifierOnlySpend P H ch N f) :=
  liftR (C := (NullifierOnlySpend P · ch N f)) (fun _ i => nf_ok hP i ch N f) fun _ a => loc_nullifier_only_spend a
theorem row_no_preemption (ch ℓ) (Y : WForm) : CleanOn 4 H (callsV P H ch ++ Y.callsV P H) →
      (NoPreemption P H ch ℓ Y) :=
  liftR (C := (NoPreemption P · ch ℓ Y)) (fun _ i => no_preemption hP i ch ℓ Y) fun _ a => loc_no_preemption a
end PrunedLedger.LedgerResults
