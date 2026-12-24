import FeeChannel.KernelChunksFront
import FeeChannel.KernelChunksBack
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem tb_ok : memo oQ.H tb = oQ.H := memo_eq _ _ (n := 58) (by decide +kernel) fun i m => (Nat.lt_or_ge i 33).elim
  (fun l => partA i (mem_range'_1.2 ⟨Nat.zero_le _, l⟩)) fun l => partB i (mem_range'_1.2 ⟨l, mem_range.1 m⟩)
abbrev oM := oH (memo oQ.H tb)
abbrev FM := FK _ tb_ok
end LedgerRules.Safe.Node
