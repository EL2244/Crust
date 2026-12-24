import EKEX.Run.Wide
import EKEX.Masks.Distinguishers
import EkexMemory.Definitions.Run

/-! # What a run of the variant has to hide

These are the hypotheses of the theorem on one run, and the sum that it gives. -/

noncomputable section
namespace EkexMemory
open EKEX Finset

/-- A pair (τ, ε) for each thing that a run has to hide. -/
structure Bounds : Type where
  blank : ℝ × ℝ
  /-- A coordinate distinguisher for Bob's mask in round `r`, with `i` of the eight permanently marked coordinates. -/
  mark : (r i : ℕ) → ℝ × ℝ
  /-- A mask on the commitment of round `r`. -/
  origin : ℕ → ℝ × ℝ
  sample : ℝ × ℝ

/-- Bob's mask in round `r`. -/
def Bounds.bob (β : Bounds) (r : ℕ) : ℝ × ℝ := ∑ i ∈ range 8, β.mark r i + (4 : ℝ) • β.mark r 0

namespace Parameters
variable (P : Parameters)

structure Hides (O : Observers) (T : ℝ) (β : Bounds) : Prop where
  blank : O.HidesBlank 53 T β.blank.1 β.blank.2 8 (P.n 0) (P.schedule.hullDim 0)
  mark : ∀ r < P.last, ∀ i < 8, O.Unmatchable 53 T (P.schedule.length r + P.schedule.added r) (P.schedule.hullDim r + P.schedule.added r)
    (P.schedule.added r + P.schedule.setAside r + i) (P.schedule.addedPairs r) (β.mark r i).1 (β.mark r i).2
  origin : ∀ r < P.last,
    O.HidesOrigin 53 T (β.origin (r + 1)).1 (β.origin (r + 1)).2 (P.schedule.length (r + 1)) (P.schedule.hullDim (r + 1)) 8
  sample : O.HidesNoise 53 T β.sample.1 β.sample.2 12 (P.n P.last) (P.schedule.hullDim P.last + 4) P.ℓ₁ P.ℓ₂

/-- Alice sends a blank commitment, or relays in a given round, for only one of her two bits. The final phase has two masks. -/
def total (β : Bounds) : ℝ × ℝ :=
  (2⁻¹ : ℝ) • (β.blank + ∑ r ∈ range P.last, β.origin (r + 1)) + ∑ r ∈ range P.last, β.bob r +
    (2 : ℝ) • β.origin P.last + (P.samples : ℝ) • β.sample

end Parameters
end EkexMemory
