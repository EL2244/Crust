import Ledger.SpendabilityRow
/-! Spendability needs only the breaks of row 6. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_spend_own_keys (ch) (R : Run Nat) (sk k N) :
    CleanOn 6 H (callsV P H ch ++ R.calls P H ++ (keys H S sk).calls H k N (epochs P ch)) →
      (SpendOwnKeys P H ch R (keys H S sk) k N) :=
  liftR (C := (SpendOwnKeys P · ch R (keys H S sk) k N)) (fun _ i => spend_own_keys_ok hP i ch R (keys H S sk) k N) fun _ a => loc_spend_own_keys a
theorem row_spend_alone (hS : S.Correct) (sk q z memo) (ch : WChain) (ℓ fee) : let K := keys H S sk; let r := sigKey H sk
    CleanOn 6 H (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee) →
      (SpendAlone P H S K r q z memo ch ℓ fee) :=
  liftR (C := (SpendAlone P · S _ _ q z memo ch ℓ fee)) (fun _ i => spend_alone hP i hS (by rfl) q z memo ch ℓ fee) fun _ a => loc_spend_alone hP a
theorem row_spend_lands (hS : S.Correct) (sk) (q : Req Nat) (z memo) (ch : WChain) (ℓ fee) (ch' : WChain) (b) :
    let K := keys H S sk; let r := sigKey H sk
    CleanOn 6 H (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee ++
        callsV P H (ch' ++ [b]) ++ q.ins.flatMap fun x => K.calls H x.1 x.2 (epochs P (ch' ++ [b]))) →
      (SpendLands P H S K r q z memo ch ℓ fee ch' b) :=
  liftR (C := (SpendLands P · S _ _ q z memo ch ℓ fee ch' b)) (fun _ i => spend_lands hP i hS (by rfl) q z memo ch ℓ fee ch' b) fun _ a => loc_spend_lands hP a
theorem row_sweep_accepted (hS : S.Correct) (sk k N pk z) (ch : WChain) :
    let K := keys H S sk; let r := sigKey H sk; let q := sweep P k N pk ch.length
    CleanOn 6 H (callsV P H ch ++ planCalls P H K q z [] (psig P H S K r q z []) ch.pub ch.length 0) →
      (SweepAccepted P H S K r k N pk z ch) :=
  liftR (C := (SweepAccepted P · S _ _ k N pk z ch)) (fun _ i => sweep_accepted hP i hS (by rfl) k N pk z ch) fun _ a => loc_sweep_accepted hP a
end PrunedLedger.LedgerResults
