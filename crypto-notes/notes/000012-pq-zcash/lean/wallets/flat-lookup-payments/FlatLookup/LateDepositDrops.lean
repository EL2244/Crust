import FlatLookup.FlatMutants
/-! Pairs dropped under an open debt: A's deposit is met late, after the row that spends it has gone. -/
namespace LedgerRules.Safe.Flat
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL List LookupSessions
def drop (m : Nat) : Option (List Nat) := (nm 1 bs Pk 4 0 4 all {}).map fun w => let w := gt 1 bs Pk w (· == 0)
  (bal 1 Pk (gt 1 bs Pk ((sy 1).gcF (tidy 1 Pk w) 4 m))).1
#guard drop 0 == some [7, 10, 3, 25] && drop 2 == some [7, 90, 10, 3, 25]
end LedgerRules.Safe.Flat
