import RelationGap.Background.Cells.Skeleta
import RelationGap.Background.FundamentalGroup.Cocycles
import Shared.Algebra.Groups.FreeGroup

/-!
# The words spelled by the 2-cells

An attaching map need not run neatly along the edges. So the word that it spells is read off by cocycles.
-/

noncomputable section

namespace RelationGap

variable {X Γ S J : Type} [TopologicalSpace X] [Group Γ]

open Disc in
/-- The value of `c` on the boundary of a square. -/
def around (c : C(Δ 1, X) → Γ) (f : C(Disc 2, X)) : Γ := c (side f 0) * c (side f 1) * c (side f 2) * c (side f 3)

/-- The 1-cells of Y are labelled by the generators S, and the 2-cells by J, and the boundary of the 2-cell `j` spells
the word `r j`, up to conjugacy. -/
structure CWSpace.Spells (Y : CWSpace) (r : J → FreeGroup S) where
  oneCell : S ≃ Y.Cell 1
  twoCell : J ≃ Y.Cell 2
  spells {Γ : Type} [Group Γ] {c : C(Δ 1, Y) → Γ} (hc : IsCocycle (Y.below 2) c) (j : J) :
    IsConj (around c (Y.map (twoCell j))) (FreeGroup.lift (fun s => c (Disc.along (Y.map (oneCell s)))) (r j))

end RelationGap
