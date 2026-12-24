import FlatLookup.MarkedNodeTable
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem c9 : Demo.part oQ.H tb 9 = true := by rw [oQ_fast]; decide +kernel
theorem c10 : Demo.part oQ.H tb 10 = true := by rw [oQ_fast]; decide +kernel
theorem c11 : Demo.part oQ.H tb 11 = true := by rw [oQ_fast]; decide +kernel
theorem c12 : Demo.part oQ.H tb 12 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.MarkedSpendScene
