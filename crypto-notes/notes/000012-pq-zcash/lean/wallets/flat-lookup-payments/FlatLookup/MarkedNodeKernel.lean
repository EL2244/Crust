import FlatLookup.MarkedCellsHead
import FlatLookup.MarkedCellsBody
import FlatLookup.MarkedCellsTail
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem tb_ok : Demo.memo oQ.H tb = oQ.H := memo_eq _ _ (n := 13) (by decide +kernel) (by
  simp only [range_eq_range', range', forall_mem_cons, Nat.reduceAdd, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]; simp)
abbrev oM := oH (Demo.memo oQ.H tb)
abbrev FM := FK _ tb_ok
theorem node_runs : (runQ oM FM sc.acc (LbQ oM) sc.cl).isSome = true := by decide +kernel
theorem calls_ok : clean oM oM.H callTab (D1 oM FM sc) = true := by decide +kernel
theorem enc_ok : clean oM oM.H callTab (EQ oM FM sc.acc) = true := by decide +kernel
theorem wit_ok : wsOk oM FM sc = true := by decide +kernel
theorem press_all : pressOk oM FM sc = true := by decide +kernel
theorem scan_all : scanOk oM sc = true := by decide +kernel
/-- kernel check that okN holds on the byte node's scene with the recorded call table; node_gives turns it into marked_ex, the instance of bytes_marked -/
theorem okK : okN oQ FF sc (fun _ => callTab) = true := by
  have g : ∀ H e, okN _ (FK H e) sc (fun _ => callTab) = true → okN oQ FF sc (fun _ => callTab) = true := fun _ e => by subst e; exact id
  refine g _ tb_ok ?_
  unfold okN; simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨⟨node_runs, calls_ok⟩, enc_ok⟩, wit_ok⟩, press_all⟩, scan_all⟩
theorem marked_ex : type_of% (node_gives okK) := node_gives okK
end LedgerRules.Safe.MarkedSpendScene
#print axioms LedgerRules.Safe.MarkedSpendScene.marked_ex
