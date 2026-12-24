import FlatLookup.MarkedNodeScene
import FlatLookup.ByteNodeData
namespace LedgerRules.Safe.MarkedSpendScene
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam Lean Elab Term
open LedgerRules.Safe.NodeL (FK FF Sc)
set_option maxRecDepth 100000
def sc : Sc := eval% (tale oQ FF).getD {}
def callTab : BT W4 := eval% tabOf oQ.H (D1 oQ FF sc ++ EQ oQ FF sc.acc)
-- Untrusted code that records the scene's hash calls in a table. The kernel checks every entry (tb_ok).
unsafe def gen : IO (BT W4) := do
  let ref ← IO.mkRef BT.nil
  let H t xs := unsafeBaseIO do let y := oQ.H t xs; ref.modify (·.put (Demo.fp t xs) (t, y :: xs)); pure y
  if okN _ (FK H lcProof) sc (fun _ => callTab) then ref.get else pure .nil
elab "tabM%" : term => do pure (toExpr (← unsafe gen))
end LedgerRules.Safe.MarkedSpendScene
