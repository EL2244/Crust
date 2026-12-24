import BuiltCircuits.Assignment.Words
/-! The blocks of the assignment, part 2 of 5. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
theorem four6 : Four 6 := by decide +kernel
theorem four7 : Four 7 := by decide +kernel
theorem four8 : Four 8 := by decide +kernel
theorem four9 : Four 9 := by decide +kernel
theorem four10 : Four 10 := by decide +kernel
theorem four11 : Four 11 := by decide +kernel
end SealedCell.Check.Built
