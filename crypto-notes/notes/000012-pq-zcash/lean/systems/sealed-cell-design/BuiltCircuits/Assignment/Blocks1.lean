import BuiltCircuits.Assignment.Words
/-! The blocks of the assignment, part 1 of 5. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
theorem four0 : Four 0 := by decide +kernel
theorem four1 : Four 1 := by decide +kernel
theorem four2 : Four 2 := by decide +kernel
theorem four3 : Four 3 := by decide +kernel
theorem four4 : Four 4 := by decide +kernel
theorem four5 : Four 5 := by decide +kernel
end SealedCell.Check.Built
