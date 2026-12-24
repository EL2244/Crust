import FeeChannel.KernelTableCheck
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem node_runs : (runQ oM FM sc.acc (LbQ oM) sc.cl).isSome = true := by decide +kernel
theorem enc_ok : clean oM oM.H callTab (EQ oM FM sc.acc) = true := by decide +kernel
theorem key_ok : (!((pol oM).ks.map (·.1)).contains sc.tk) = true := by decide +kernel
theorem wit_ok : sc.ws.all (fun x => (R oM ((FM).at' x.1) (upH H0 ((FM).h x.1)) ((FM).Au x.1) x.2.1 x.2.2).any (·.all (Ver sc.acc ·)) && match x.2.1 with | .d .. => false | _ => true) = true := by decide +kernel
end LedgerRules.Safe.Node
