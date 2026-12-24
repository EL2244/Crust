import Vrf.Ring.Witness.Pins
import Vrf.Ring.Proof.ComColl
import Vrf.Core.Proof.PinsBase
/-! # Pins for the games of the assumptions

Elsewhere: `pair_prf` and Witness/Prf.lean for `prf`, and `guess_wins` for `com`. -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal
/-- Pin: a collision needs two keys with one value. -/
theorem coll_pin (W : Ideal.World) {K A V : Type} (f : K → A → V) (a k k') :
    coll (W := W) (fun k a => .pure (f k a)) (pure (some (a, k, k'))) = (if k ≠ k' ∧ f k a = f k' a then 1 else 0) ∧
    coll (W := W) (fun k a => .pure (f k a)) (pure none) = 0 :=
  ⟨(pr_pure W (∃ b j j', some (a, k, k') = some (b, j, j') ∧ j ≠ j' ∧ f j b = f j' b)).trans
      (if_congr ⟨fun ⟨_, _, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, _, rfl, h⟩⟩ rfl rfl),
    (pr_pure W (∃ b j j', none = some (b, j, j') ∧ j ≠ j' ∧ f j b = f j' b)).trans (if_neg fun ⟨_, _, _, e, _⟩ => nomatch e)⟩
/-- Names the key once two calls were made. -/
def afterTwo (W : Ideal.World) : Labeller (W := W) (K := Unit) (A := Unit) fun _ _ => .pure () :=
  ⟨fun _ log _ _ => if log.length = 2 then some () else none, fun _ _ _ _ _ _ => rfl⟩
/-- Pins: the labeller sees all earlier calls, a pair keeps its first label, and a pair that was not presented does not count. -/
theorem com_pin (W : Ideal.World) (z : W.Z) : let done : ComAdv W Unit Unit Unit := .ret [(((), ()), ())]
    let ask (k : ComAdv W Unit Unit Unit) : ComAdv W Unit Unit Unit := .ask (.inl z) fun _ => k
    let shown (k : ComAdv W Unit Unit Unit) : ComAdv W Unit Unit Unit := .ask (.inr ((), ())) fun _ => k
    com (afterTwo W) (ask (ask (shown done))) = 0 ∧ com (afterTwo W) (ask (shown done)) = 1 ∧
      com (afterTwo W) (shown (ask (ask (shown done)))) = 1 ∧ com (afterTwo W) done = 0 := by
  intro done ask shown
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [com_eq, done, ask, shown, lawWith, comRun, Wins, Labeller.present, afterTwo, Calc.pure, PMF.pure_bind]
end Vrf.Ring.Witness
