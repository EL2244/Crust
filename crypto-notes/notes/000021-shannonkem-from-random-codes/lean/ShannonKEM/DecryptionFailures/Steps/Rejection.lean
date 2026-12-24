import ShannonKEM.GeneralForm.Channel
import ShannonKEM.DecryptionFailures.Steps.BlockModel
/-! This file defines `RejectionBound`, the statement that uniformly drawn secret vectors fail the
overlap test with at most a given probability. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Scheme
variable (n l t : ℕ) (K : OverlapBounds)
/-- For any set of `n` positions, `l` independent uniform vectors of weight `t` fail the overlap
test with bounds `K` with probability at most `β`. -/
def RejectionBound (β : ℚ) : Prop := ∀ (κ : Type) [Fintype κ], Nat.card κ = n → (Pr fun e : Fin l → OfWeight κ t => ¬ PassesOverlapTest K fun i => (e i).1) ≤ β
end ShannonKEM.Slots
