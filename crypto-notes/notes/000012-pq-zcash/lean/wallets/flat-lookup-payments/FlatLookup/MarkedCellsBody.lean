import FlatLookup.MarkedNodeTable
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem c5 : Demo.part oQ.H tb 5 = true := by rw [oQ_fast]; decide +kernel
theorem c6 : Demo.part oQ.H tb 6 = true := by rw [oQ_fast]; decide +kernel
theorem c7 : Demo.part oQ.H tb 7 = true := by rw [oQ_fast]; decide +kernel
theorem c8 : Demo.part oQ.H tb 8 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.MarkedSpendScene
