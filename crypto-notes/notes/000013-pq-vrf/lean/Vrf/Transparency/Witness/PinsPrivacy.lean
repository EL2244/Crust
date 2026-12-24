import Vrf.Transparency.Witness.Privacy
/-! # Pins of Theorem 2: what the game serves after the first challenge, and what the test may try -/
noncomputable section
namespace Vrf.Transparency.Toy
open Classical Common Vrf.Nizk Vrf.Core Labelling
/-- After a challenge: a lookup with its proof in that generation, then an insertion and a lookup in the next. -/
def after : Att Prop := do
  let y : Option Bool ← call (Call.challenge false false)
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true])
  let r : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  let z : Option Bool ← call (Call.insert true)
  let c : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true])
  pure (y.isSome ∧ a.map (·.2.2) = some (some false) ∧ r.isSome ∧ ∃ v, z = some v ∧ c = some (true, [v], some false))
/-- A second challenge, in the same generation or in a later one. -/
def second (turn : Bool) : Att Prop := do
  let y : Option Bool ← call (Call.challenge false false)
  let r : Bool ← if turn then (·.isSome) <$> call Call.rotate else pure true
  let y' : Option Bool ← call (Call.challenge true true)
  pure (y.isSome ∧ r ∧ y'.isSome)
/-- A lookup after the challenge, which wins if its proof shows the key. -/
def readLookup : Att Prop := do
  let y : Option Bool ← call (Call.challenge false true)
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [])
  pure (a.map (·.2.2) = some (y.map not))
def Later : Prop := (∀ b, chance (mute _ _) (game after b) = 1 ∧ ∀ turn, chance (mute _ _) (game (second turn) b) = 1) ∧
  Even readLookup ∧ Wins (Witness.sending (mute _ _) (·.2)) (game readLookup)
/-- The distinguisher with `test` tries only keys read from queries. Here every key opens a real public key and none opens an ideal
one, yet with no guess the test gains nothing. -/
def NoSearch : Prop := ∀ two t b A, lab.fresh W t (lab.teller (mute lab.rel _) id Says.pubs two true t (game A b)) = 0

set_option maxHeartbeats 2000000 in
theorem later : Later := by
  refine ⟨Bool.forall_bool.2 ⟨⟨?_, Bool.forall_bool.2 ⟨?_, ?_⟩⟩, ?_, Bool.forall_bool.2 ⟨?_, ?_⟩⟩, ?_, ?_⟩
  all_goals
    simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Wins, chance, Toy.Even, pr_val, game, run, front, real, realBack, key,
      lab, mute, Witness.sending, left_sample, Function.update, after, second, readLookup]
    try simp [bind, Prog.bind, call, sample, pure, val_ret, val_ask, val_draw, ans]
theorem noSearch : NoSearch := fun two t b A => by
  rw [fresh_eq, teller_serve _ _ _ _ _ fun _ _ => rfl, teller_serve _ _ _ _ _ fun _ _ => rfl,
    pr_zero _ (Hop.leaves_map _ fun _ => by simp [mute]), pr_zero _ (Hop.leaves_map _ fun _ => by simp [mute]), sub_self]
end Vrf.Transparency.Toy
