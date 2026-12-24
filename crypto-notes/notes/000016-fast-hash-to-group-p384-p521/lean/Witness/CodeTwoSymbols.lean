import Witness.CodeMaps

/-! # Two symbols and a root, on every input -/
namespace HashToGroup.Others
open Standards Baseline Small

theorem twoSymbols_23 : grid (twoSymbols (curve 23 15)) = twoSymbols23_15 := by decide +kernel

end HashToGroup.Others
