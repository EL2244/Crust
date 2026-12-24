import Vrf.Hash.ChainTree.Witness.Controls
import Vrf.Hash.ChainTree.Proof.Figures
/-! # The chain tree and the Merkle table are correct and unique -/
namespace Vrf.Hash
theorem chainTree : ChainTree.Correct ∧ ChainTree.Extracts ∧ ChainTree.Unique :=
  ⟨ChainTree.correct, ChainTree.extracts, ChainTree.unique⟩
theorem table : Table.Correct ∧ Table.Extracts ∧ Table.Unique := ⟨Table.correct, Table.extracts, Table.unique⟩
theorem treeFigures : TreeFigures := figures
theorem treeNumbers : BelowSearch ∧ Separated ∧ Sizes := ⟨belowSearch, separated, sizes⟩
open ChainTree.Witness in
theorem treeControls : Pins ∧ TablePins ∧ Broken ∧ Inhabited' := ⟨pins, tablePins, broken, inhabited'⟩
end Vrf.Hash
