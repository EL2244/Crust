import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem

/-! The proposition `RowStatement` says that the rows are pseudorandom, given pads, tables encrypted under labels
(`CarriesAll`) and a hard hint problem. The losses in size and advantage are a fixed power of a bound `Z` on the
numbers of points, rows, names, columns and masks. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X Name Col Mask : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]

/-- The law of rows, obtained from pads, carried tables and the planted problem, with `Z` a bound on all sets. -/
def RowStatement : Prop :=
  ∃ k, ∀ {X V Jx R P : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Jx] [Bits R] [Bits P] [Finite P]
    [Nonempty P] (T : PadTree X) (φ : R × (V → F2) → V → P) (v₀ : V) {idx Z s s' : ℕ} {ε : ℝ},
    T.Holds idx Z s ε → CarriesAll φ X (Item T V) (·.1) (Fintype.card Jx) Z s ε → ¬Solved φ v₀ s ε →
    2 ^ Fintype.card X + 2 ^ idx + Fintype.card (RowName T V Jx) + Fintype.card (RowCol T V Jx) +
      Fintype.card (RowMask T V) + 2 ≤ Z → s' + Z ^ k ≤ s →
    ∀ (D Sg : Finset X) (S : RowName T V Jx → Finset X), Disjoint D Sg → (rows T V Jx D Sg S).Holds idx s' (Z ^ k * ε)

end Pke.IndependentFactors
