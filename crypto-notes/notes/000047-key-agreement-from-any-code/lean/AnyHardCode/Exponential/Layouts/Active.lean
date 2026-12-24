import AnyHardCode.Exponential.ColumnsTime
import AnyHardCode.Exponential.Layouts.Test
import AnyHardCode.Exponential.Layouts.Time

/-! # Active layouts (Definition 12.5)

The parties use a layout only if its last line is visibly false. For a fixed `ℓ` they can decide this in polynomial time. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

/-- The layout is valid, and Bob's test tells the orbit of `τ • x` under the masks on the free columns from that of `x`. -/
def Layout.Active {F : Type} [Field F] {n y : ℕ} (L : Layout F n y) (ℓ cap : ℕ) (x : Code F n) : Prop :=
  L.Valid cap ∧ ¬Resembles ℓ L.free x (L.target • x)

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)]
  {n y : α → ℕ} {ℓ : ℕ} {x x' : ∀ a, Code (F a) (n a)}

theorem ptime_placings (hF : PRing e F) (hn : PTime e n) (k : ℕ) : PTime e fun a => placings (F a) (n a) k := by
  induction k with
  | zero => simp only [placings]; polytime
  | succ k ih => simp only [placings]; polytime

@[ptime] theorem pdec_resembles {Z : ∀ a, Finset (Fin (n a))} (hF : PRing e F) (hn : PTime e n) (hZ : PTime e Z)
    (hx : PTime e x) (hx' : PTime e x') : PDec e fun a => Resembles ℓ (Z a) (x a) (x' a) := by
  have windows : Listed e fun a => {D : Finset (Fin (n a)) // #D ≤ ℓ} := Listed.card_le_const (by polytime) ℓ
  have placings := ptime_placings hF hn ℓ
  simp only [resembles_iff, EqualAwayFrom]
  refine PDec.all windows (PDec.bex placings.weaken ?_)
  polytime

@[ptime] theorem Layout.pdec_active {L : ∀ a, Layout (F a) (n a) (y a)} {cap : α → ℕ} (hF : PRing e F) (hn : PTime e n)
    (hL : PTime e L) (hcap : PTime e cap) (hx : PTime e x) : PDec e fun a => (L a).Active ℓ (cap a) (x a) := by
  unfold Layout.Active
  polytime

end AnyHardCode
