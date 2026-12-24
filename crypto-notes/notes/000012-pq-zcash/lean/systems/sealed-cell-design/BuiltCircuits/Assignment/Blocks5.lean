import BuiltCircuits.Assignment.Words
/-! The blocks of the assignment, part 5 of 5. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
theorem four24 : Four 24 := by decide +kernel
theorem four25 : Four 25 := by decide +kernel
theorem four26 : Four 26 := by decide +kernel
theorem four27 : Four 27 := by decide +kernel
theorem four28 : Four 28 := by decide +kernel
end SealedCell.Check.Built
