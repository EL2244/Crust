import BuiltCircuits.Value
import BuiltCircuits.Cells
import BuiltCircuits.Data.Clearing
/-! The runs in the kernel refuse faulty circuits: P with one constraint blanked, and a cell whose first copy of the signature check is listed one block off. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
noncomputable def blanked : Input := { sealed15 with g := { sealed15.g with lin := sealed15.g.lin.set 40 [] } }
theorem blanked_refused : (checkP (par Sealed15.params) ⟨0, 0, 0, []⟩ (entry Sealed15.params) blanked (tableB blanked.g)).toBool = false := by
  rw [checkP.over_eq _ steps, tableB_eq]; decide +kernel
noncomputable def moved : Circuit := { cell48 [] with keys := (cell48 []).keys.modify 0 (·.modify 1 (· + 1)) }
theorem moved_refused : ¬ Passes moved (cellPar Cell48.params) := by unfold Passes; decide +kernel
/-- The number of digits and the first block in clearing_built are those of the file. -/
example : Clearing.params = [5, 384] := rfl
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.blanked_refused
#print axioms SealedCell.Check.Built.moved_refused
