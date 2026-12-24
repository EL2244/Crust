import CollisionNP.Runs
import CollisionNP.Statements

/-!
# Whatever Sam decides is in AM ∩ coAM (Theorem 1.2)

Sam's answers are tame draws (`drawable_sam`, by the entropy bound). Merlin can prove how likely a process of such draws is
to accept (`provableBelow_process`, by the lists and the lottery). So he can prove how likely each verdict is.
-/

noncomputable section

namespace CollisionNP

open Complexity

/-- Merlin can prove how likely an algorithm is to give the verdict `b`, if its oracle's answers are tame draws. -/
theorem Reduction.provableBelow_of_drawable {α Q A : Type} [Coded α] [Coded Q] [Coded A] (R : Reduction α Q A)
    {ν : Q → Law A} (hν : Drawable enc ν) (hA : Recognized enc fun _ : Unit => A) (b : Bool) :
    ProvableBelow enc fun x => (R.verdictFresh ν x).pr (· = b) := by
  obtain ⟨rounds, query, output, -⟩ := R.algorithm_polyTime
  obtain ⟨_, bound, short⟩ := R.short_answers hν
  have pair : PTime (ext enc fun _ : α × List Bool => List A) fun p => (p.1, p.2) := PTree.self
  have fixedCoins := provableBelow_process (next := fun x l => ν (R.algorithm.query x l))
    (accept := fun x l => R.algorithm.output x l = b) (hν.pull _ (query.call pair))
    (hA.pull (fun _ => ()) (.const (enc ()))) rounds.ptime (.eq (output.call pair) (.const b))
    bound fun x l h _ => short x l h
  exact fixedCoins.mean_coins R.coins_polyTime

/-- Merlin can prove how likely an algorithm with access to Sam is to give the verdict `b`. -/
theorem Reduction.provableBelow_verdictFresh {α : Type} [Coded α] (R : Reduction α Query Answer) (b : Bool) :
    ProvableBelow enc fun x => (R.verdictFresh Sam x).pr (· = b) :=
  R.provableBelow_of_drawable (drawable_sam .self) (by ptime) b

/-- **Theorem 1.2.** -/
theorem main_theorem : MainTheorem := fun _ _ _ R _ bounded decides =>
  decides.inAMAndCoAM bounded R.provableBelow_verdictFresh

end CollisionNP
