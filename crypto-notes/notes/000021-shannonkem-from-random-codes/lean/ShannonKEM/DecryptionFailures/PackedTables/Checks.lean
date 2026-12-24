import ShannonKEM.DecryptionFailures.Steps.BlockBounds
/-! Two loops and a minimum, written so that the kernel evaluates them quickly. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open NoiseLaw NoiseLaw.Packed ShannonKEM.Tables.Metrics
namespace Checks
/-- The test `f` holds for every element of the list. -/
def all {α : Type} (l : List α) (f : α → Bool) : Bool := l.rec true fun a _ z => f a && z
/-- The test `f` holds for every number below `n`. -/
def upto (f : ℕ → Bool) (n : ℕ) : Bool := n.rec true fun i z => f i && z
/-- The minimum, computed without a comparison. -/
def mn (a b : ℕ) : ℕ := force a fun a => a.sub (a.sub b)
end Checks
open Checks
end ShannonKEM.ReedSolomon
