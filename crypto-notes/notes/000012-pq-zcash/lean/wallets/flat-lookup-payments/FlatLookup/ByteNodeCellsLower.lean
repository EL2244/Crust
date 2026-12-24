import FlatLookup.ByteNodeTable
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem c8 : Demo.part oQ.H tb 8 = true := by rw [oQ_fast]; decide +kernel
theorem c9 : Demo.part oQ.H tb 9 = true := by rw [oQ_fast]; decide +kernel
theorem c10 : Demo.part oQ.H tb 10 = true := by rw [oQ_fast]; decide +kernel
theorem c11 : Demo.part oQ.H tb 11 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.NodeL
