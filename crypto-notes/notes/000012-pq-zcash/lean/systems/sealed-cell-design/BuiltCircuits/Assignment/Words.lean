import CircuitCheck.ValueInstance
import KernelRun.Lookup
import BuiltCircuits.Assignment.Data
/-! The prototype's assignment for P, as a function of the column. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
/-- the data of block 32 + b -/
noncomputable def block (b : Nat) : List K := (nth Assignment.distinct ((nth Assignment.places b).getD 0)).getD []
noncomputable def assignment (c : Nat) : K := Toy.words (block (c / 256 - 32)) (c % 256)
/-- The distinct blocks from place 4 k on, four of them, are true calls. -/
def Four (k : Nat) : Prop := ∀ d ∈ (Assignment.distinct.drop (4 * k)).take 4, Toy.Ok d
instance (k) : Decidable (Four k) := by unfold Four; infer_instance
end SealedCell.Check.Built
