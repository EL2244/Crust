import FlatLookup.ByteNodeTableCheck
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem calls_ok : clean oM oM.H callTab (D1 oM FM sc) = true := by decide +kernel
end LedgerRules.Safe.NodeL
