import FlatLookup.ByteNodeTable
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem c4 : Demo.part oQ.H tb 4 = true := by rw [oQ_fast]; decide +kernel
theorem c5 : Demo.part oQ.H tb 5 = true := by rw [oQ_fast]; decide +kernel
theorem c6 : Demo.part oQ.H tb 6 = true := by rw [oQ_fast]; decide +kernel
theorem c7 : Demo.part oQ.H tb 7 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.NodeL
