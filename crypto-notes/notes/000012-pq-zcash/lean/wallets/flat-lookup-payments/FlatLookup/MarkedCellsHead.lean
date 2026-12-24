import FlatLookup.MarkedNodeTable
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem c0 : Demo.part oQ.H tb 0 = true := by rw [oQ_fast]; decide +kernel
theorem c1 : Demo.part oQ.H tb 1 = true := by rw [oQ_fast]; decide +kernel
theorem c2 : Demo.part oQ.H tb 2 = true := by rw [oQ_fast]; decide +kernel
theorem c3 : Demo.part oQ.H tb 3 = true := by rw [oQ_fast]; decide +kernel
theorem c4 : Demo.part oQ.H tb 4 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.MarkedSpendScene
