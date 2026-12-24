import FlatLookup.ByteNodeTable
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem c12 : Demo.part oQ.H tb 12 = true := by rw [oQ_fast]; decide +kernel
theorem c13 : Demo.part oQ.H tb 13 = true := by rw [oQ_fast]; decide +kernel
theorem c14 : Demo.part oQ.H tb 14 = true := by rw [oQ_fast]; decide +kernel
theorem c15 : Demo.part oQ.H tb 15 = true := by rw [oQ_fast]; decide +kernel
end LedgerRules.Safe.NodeL
