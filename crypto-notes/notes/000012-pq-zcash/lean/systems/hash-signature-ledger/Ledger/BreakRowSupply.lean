import Ledger.SupplyRow
/-! Supply needs only the breaks of row 3. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_supply (ch) (Ns : List (Full Nat)) :
    CleanOn 3 H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) →
      (SupplyForm P H ch Ns) :=
  liftR (C := (SupplyForm P · ch Ns)) (fun _ i => supply_ok hP i ch Ns) fun _ a => loc_supply hP a
end PrunedLedger.LedgerResults
