import FlatLookup.ByteNodeTableCheck
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem node_runs : (runQ oM FM sc.acc (LbQ oM) sc.cl).isSome = true := by decide +kernel
theorem enc_ok : clean oM oM.H callTab (EQ oM FM sc.acc) = true := by decide +kernel
theorem wit_ok : wsOk oM FM sc = true := by decide +kernel
end LedgerRules.Safe.NodeL
