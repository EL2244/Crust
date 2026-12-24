import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import ThreeXors.ThinTables.Windows.LargeIntersections
import Foundations.PolyTime.Search.Draw

/-! If the signature can be listed, then a nearly uniform label can be drawn from uniform bits in polynomial time. This
is the sampling from a product of Lemma 29.1, applied to labels. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {C : α → Codes} [∀ a, (C a).IsCoded] (h : UCodes e C)
include h

/-- The coins of a label range over a product of listed sets, so they can be drawn almost uniformly in polynomial
time. -/
theorem UCodes.drawable_coins : Drawable e fun a => (C a).Coins := by
  obtain ⟨region, area, chunk, plain, part, cell⟩ := h
  refine .prod (.pi ?_ ?_) (.prod (.pi ?_ ?_) (.prod (.pi ?_ ?_) (.pi ?_ ?_)))
  all_goals first | (refine Listed.drawable ?_; ptime) | ptime

/-- The label is computable from its coins in polynomial time. -/
theorem UCodes.label {ω : ∀ a, (C a).Coins} (hω : PTime e ω) : PTime e fun a => (ω a).label := by
  obtain ⟨region, area, chunk, -⟩ := h
  unfold Codes.Coins.label
  ptime

end Pke.IndependentFactors
