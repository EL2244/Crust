import FlatLookup.SeedNodeTable
namespace LedgerRules.Safe.SeedRestoreScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem c6 : Demo.part oQ.H tb 6 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.SeedRestoreScene
