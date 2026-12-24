import FlatLookup.ByteNodeCellsHead
import FlatLookup.ByteNodeCellsUpper
import FlatLookup.ByteNodeCellsLower
import FlatLookup.ByteNodeCellsTail
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem tb_ok : Demo.memo oQ.H tb = oQ.H := memo_eq _ _ (n := 16) (by decide +kernel) (by
  simp only [range_eq_range', range', forall_mem_cons, Nat.reduceAdd, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]; simp)
abbrev oM := oH (Demo.memo oQ.H tb)
abbrev FM := FK _ tb_ok
end LedgerRules.Safe.NodeL
