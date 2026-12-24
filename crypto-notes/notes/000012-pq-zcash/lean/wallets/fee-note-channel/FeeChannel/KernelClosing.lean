import FeeChannel.KernelTableCheck
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem press_all : (sc.lg.all fun l => (pr oM FM l.1 l.2.1 l.2.2.1).any (·.1.1.2.2 == l.2.2.2) && l.2.1.c.avk oM 2 l.2.1.sd == au oM) = true := by decide +kernel
theorem last_ok : last oM FM = true := by decide +kernel
end LedgerRules.Safe.Node
