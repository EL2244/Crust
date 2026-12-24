import EvaluationWithoutOT.Attacks
import EvaluationWithoutOT.Sanity.Composition

/-!
# A fail-stop cheater is an efficient adversary

The lower bound on the bias speaks of fail-stop cheaters, and the upper bounds speak of arbitrary efficient adversaries.
This file checks that the former are among the latter, so that the bounds can be compared.
-/

namespace EvaluationWithoutOT
open Complexity Shared Filter

variable {O : Oracle} {m : Model}

/-- The beginning of a random string is a random string. -/
private theorem randomString_map_take {n k : ℕ} (le : n ≤ k) : (randomString k).map (List.take n) = randomString n := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine Law.ext' fun φ => (ex_randomString_add ..).trans (Law.ex_congr_support _ fun r hr => ?_)
  simp [List.take_left' (length_of_mem_randomString hr)]

/-- **A fail-stop cheater is an efficient adversary.** It cuts its tape from its coins, and then computes whether to
quit and what the honest party would say. -/
theorem Protocol.IsEfficient.failStop {P : ℕ → Protocol Bool} (hP : Protocol.IsEfficient m O P) {p : Party}
    {quits : ℕ → View → Bool} (hq : Efficient m O quits) :
    EfficientAdversary m O fun κ => (P κ).failStop p (quits κ) := by
  have select : Efficient m O fun _ (x : (View × Bool) × BitString) => if x.1.2 then none else some x.2 :=
    .of_polyTime (by polytime)
  have say := hP.say.comp (φ := fun x : View × Bool => (p, x.1)) (by polytime)
  have message : Efficient m O fun κ v => if quits κ v then none else some ((P κ).say p v) :=
    hq.andThen (say.andThen select)
  have length := hP.length.comp (φ := fun _ : BitString × List BitString => ()) (by polytime)
  have cheater := length.andThen <|
    message.comp (φ := fun x : (BitString × List BitString) × ℕ => ⟨[], x.1.1.take x.2, x.1.2⟩) (by polytime)
  obtain ⟨c, enough⟩ := Efficient.polyBounded hP.length
  refine ⟨c, _, cheater, fun κ => ?_⟩
  simp only [Protocol.failStop, ← randomString_map_take (enough κ), Law.map_map]
  rfl

theorem fail_stop_cheaters_count : FailStopCheatersCount := by
  intro O R P unfair coin fair
  obtain ⟨quits, efficient, biased⟩ := unfair .uniform P coin.efficient coin.tosses
  have bounded := eventually_all.2 fun p => eventually_all.2 fun i =>
    fair p _ (coin.efficient.failStop (p := !p) (efficient p i)).nonuniform
  obtain ⟨κ, ⟨p, i, large⟩, pos, small⟩ := (biased.and (coin.tosses.rounds_pos.and bounded)).exists
  refine large.not_ge ((small p i).trans ?_)
  dsimp only
  gcongr
  exact coin.rounds κ

end EvaluationWithoutOT
