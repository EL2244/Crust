import Vrf.Ring.Quantum.Statement.AnyKey
import Vrf.Ring.Quantum.Statement.Sound
import Vrf.Ring.Statement.Presets
/-! # The error of soundness in the model's hashes

These are the random oracles of Statement/Instance.lean, with a chain of four digests. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Vole Vrf.Qrom
open Quantum (Tabled)

/-- The bound on soundness, where a verification makes `nv` calls. -/
def wiredErr (nv q d h : ℕ) : ℝ := soundErr 4 (Core.work q d (h + 2 * nv))
/-- Up to the work 2^120 the error is at most 5W/2^128. -/
def WiredFigure : Prop := ∀ w : ℝ, 0 ≤ w → w ≤ 2 ^ 120 → soundErr 4 w ≤ 5 * w / 2 ^ 128

end Vrf.Ring
