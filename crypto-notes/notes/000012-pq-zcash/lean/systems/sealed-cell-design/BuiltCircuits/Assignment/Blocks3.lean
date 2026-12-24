import BuiltCircuits.Assignment.Words
/-! The blocks of the assignment, part 3 of 5. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
theorem four12 : Four 12 := by decide +kernel
theorem four13 : Four 13 := by decide +kernel
theorem four14 : Four 14 := by decide +kernel
theorem four15 : Four 15 := by decide +kernel
theorem four16 : Four 16 := by decide +kernel
theorem four17 : Four 17 := by decide +kernel
end SealedCell.Check.Built
