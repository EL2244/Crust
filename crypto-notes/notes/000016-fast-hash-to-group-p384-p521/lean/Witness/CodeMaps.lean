import Gen.Others
import Spec.Baselines
import Spec.Points
import Witness.Cases

/-! # The compared maps on small curves, evaluated by the kernel on every input -/
namespace HashToGroup.Others
open Standards Baseline Small

variable {p : Nat} [NeZero p]

def grid (f : GF p → GF p → Option (GF p × GF p)) : List (List Nat) :=
  (GF.elements p).map fun s => (GF.elements p).map fun t => (f s t).elim 0 fun (x, y) => p * x.val + y.val

def root (x : GF p) : GF p := (SQRT x).2

theorem sswuTwice_23 : grid (sswuTwice (curve 23 15) root 7) = sswuTwice23_15 := by decide +kernel
theorem sswuAlmost_23 : grid (sswuTwiceAlmost (curve 23 15) root 7) = sswuAlmost23_15 := by decide +kernel
theorem totalTwice_23 : grid (totalTwice (curve 23 15)) = totalTwice23_15 := by decide +kernel

end HashToGroup.Others
