import FlatLookup.SeedCellsHead
import FlatLookup.SeedCellsBody
import FlatLookup.SeedCellsTail
namespace LedgerRules.Safe.SeedRestoreScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo List Fam
open LedgerRules.Safe.NodeL (FK FF wsOk)
set_option maxRecDepth 100000
theorem tb_ok : Demo.memo oQ.H tb = oQ.H := memo_eq _ _ (n := 7) (by decide +kernel) (by
  simp only [range_eq_range', range', forall_mem_cons, Nat.reduceAdd, c0, c1, c2, c3, c4, c5, c6]; simp)
/-- KERNEL instance of whole_seed on THE byte node -/
theorem okK : okN oQ FF sc = true :=
  have g : ∀ H e, okN _ (FK H e) sc = true → okN oQ FF sc = true := fun _ e => by subst e; exact id
  g _ tb_ok (by decide +kernel)
theorem seed_ex (z) : type_of% (node_gives okK z) := node_gives okK z
end LedgerRules.Safe.SeedRestoreScene
#print axioms LedgerRules.Safe.SeedRestoreScene.seed_ex
