import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Circuit.ClassW

/-! # Sums of products with small circuits

`HasForm` says that a table that depends on a key is a sum of cylinder intersections, whose factors are computed from
the key by circuits of a given size. This is the input of Theorem 18.17 when circuit sizes are tracked. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

/-- `f y` is a sum, indexed by `I`, of products with one factor for each `v : P`. That factor is blind to `B v`, and a
circuit of size `S` computes it from `y`. -/
def HasForm {X Y P : Type} [Fintype X] [Bits Y] [Fintype P] (f : Y → Table X) (B : P → Finset X)
    (I : Type) [Fintype I] (S : ℕ) : Prop :=
  ∃ h : I → P → Y → Table X, (∀ ι v y, h ι v y ∈ Bl (B v)) ∧ (∀ ι v, HasCirc (h ι v) S) ∧
    ∀ y, f y = ∑ ι, ∏ v, h ι v y

end Pke.Keys.Forehead
