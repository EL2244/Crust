import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime
import Shared.Probability.Basic

/-! # Two ways to rearrange pairs -/

noncomputable section
namespace WhiteBox
open Complexity

/-- A uniform list of pairs is a pair of uniform lists. -/
theorem law_unzip {ι X Y Z : Type} [Finite ι] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (f : (ι → X × Y) → Z) :
    law f = (unif (ι → X)).bind fun x => law fun y : ι → Y => f fun j => (x j, y j) :=
  (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => X) fun _ => Y).symm f).symm.trans (law_prod _)

/-- The pair with `x` in place `σ` and `y` in the other place. -/
def arrange {X : Type} (σ : F2) (x y : X) : F2 → X := fun β => if β = σ then x else y

theorem arrange_bijective {X : Type} (σ : F2) : Function.Bijective fun z : X × X => arrange σ z.1 z.2 := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun f => (f σ, f (σ + 1)), fun z => by simp [arrange], fun f => funext fun β => ?_⟩
  unfold arrange
  dsimp only
  split_ifs with same
  exacts [congrArg f same.symm, congrArg f (F2.add_one_eq_of_ne same)]

theorem comp_arrange {X Y : Type} (f : F2 → X → Y) (σ : F2) (x y : X) :
    (fun β => f β (arrange σ x y β)) = arrange σ (f σ x) (f (σ + 1) y) := funext fun β => by
  unfold arrange
  split_ifs with same
  exacts [by rw [same], by rw [F2.add_one_eq_of_ne same]]

@[ptime] theorem ptime_arrange {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {σ : α → F2} {x y : ∀ a, X a}
    (hσ : PTime e σ) (hx : PTime e x) (hy : PTime e y) : PTime e fun a => arrange (σ a) (x a) (y a) := by
  unfold arrange; ptime

end WhiteBox
