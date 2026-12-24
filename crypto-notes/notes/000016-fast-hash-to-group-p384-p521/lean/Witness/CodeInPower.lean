import Spec.InPower
import Witness.CodeMaps

/-! # The maps with the inversion inside the power, on every input -/
namespace HashToGroup.Others
open Standards Baseline Small

theorem sixthAlmost_23 : grid (fun t u => SixthRoot.ALMOST (curve 23 15) (t, u)) = sixthAlmost23_15 := by decide +kernel
theorem fourthAlmost_47 : grid (fun u v => FourthRoot.ALMOST (curve 47 15) (u, v)) = fourthAlmost47_15 := by decide +kernel

end HashToGroup.Others
