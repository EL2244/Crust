import FlatLookup.ByteNodeTableCheck
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem press_all : pressOk oM FM sc = true := by decide +kernel
theorem scan_all : scanOk oM sc = true := by decide +kernel
end LedgerRules.Safe.NodeL
