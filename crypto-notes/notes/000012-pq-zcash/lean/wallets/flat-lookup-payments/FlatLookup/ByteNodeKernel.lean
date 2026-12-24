import FlatLookup.ByteNodeRunChecks
import FlatLookup.ByteNodeCallCheck
import FlatLookup.ByteNodePayChecks
namespace LedgerRules.Safe.NodeL
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
/-- KERNEL instance on THE byte node: all premises of final and bytes_sync hold and no event occurs -/
theorem okK : okN oQ FF sc (fun _ => callTab) = true := by
  have g : ∀ H e, okN _ (FK H e) sc (fun _ => callTab) = true → okN oQ FF sc (fun _ => callTab) = true := fun _ e => by subst e; exact id
  refine g _ tb_ok ?_
  unfold okN; simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨⟨node_runs, calls_ok⟩, enc_ok⟩, wit_ok⟩, press_all⟩, scan_all⟩
theorem node_ex (pre) : type_of% (node_gives okK pre) := node_gives okK pre
end LedgerRules.Safe.NodeL
#print axioms LedgerRules.Safe.NodeL.node_ex
