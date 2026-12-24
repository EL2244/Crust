import WalkingOut.Oracle.Forest.Definitions

/-!
# A protocol as a sequence of turns (Section 10.5)

In a turn, which the paper calls a phase, one party computes an output from its coins, the messages so far and its
queries to the oracle. The output is either a message, which is announced, or a key, which is not.
-/

namespace WalkingOut.Oracle
open Cryptography Function

/-- A protocol with coins in `Cn` and messages in `M`, whose parties make composite queries. -/
structure Turns (W : Forest) (Cn M : Type) : Type where
  /-- The number of turns. -/
  count : ℕ
  /-- Whose turn it is: `false` for Alice and `true` for Bob. -/
  speaker : ℕ → Bool
  /-- The output of a turn, from the party's coins and the messages so far. -/
  program : ℕ → Cn → List M → QueryAlg W.Query W.Answer M
  /-- The message that shows that output, or hides it. -/
  announce : ℕ → M → M
  /-- A party's output before its first turn. -/
  init : M

namespace Turns
variable {W : Forest} {Cn M : Type} (T : Turns W Cn M) (O : W.Query → W.Answer) (c : Bool → Cn)

/-- Each turn makes at most `n` queries. -/
def AtMost (n : ℕ) : Prop := ∀ e coins sent, (T.program e coins sent).AtMost n

/-- All the queries have cut-off at most `θ`. -/
def Within (θ : ℕ) : Prop := ∀ e coins sent, (T.program e coins sent).Within (Forest.CutOff θ)

/-- The messages of the first `e` turns, and the latest output of each party, for the oracle `O` and the coins `c`. -/
def play : ℕ → List M × (Bool → M)
  | 0 => ([], fun _ => T.init)
  | e + 1 =>
    let before := play e
    let output := (T.program e (c (T.speaker e)) before.1).run O
    (before.1 ++ [T.announce e output], update before.2 (T.speaker e) output)

@[simp] theorem length_play (e : ℕ) : (T.play O c e).1.length = e := by
  induction e <;> simp [play, *]

/-- Message `e` of a session is what its turn `e` announces. -/
theorem getElem?_play {e E : ℕ} (lt : e < E) :
    (T.play O c E).1[e]? = some (T.announce e ((T.program e (c (T.speaker e)) (T.play O c e).1).run O)) := by
  induction lt with
  | refl => simp [play]
  | step lt ih => exact (List.getElem?_append_left (by simpa using lt)).trans ih

/-- A session of `e` turns makes at most `e n` queries. -/
theorem hasQueries_play {n : ℕ} (few : T.AtMost n) (c : Bool → Cn) (e : ℕ) : HasQueries (T.play · c e) (e * n) := by
  induction e with
  | zero => exact .const _
  | succ e ih =>
    rw [Nat.succ_mul]
    exact ih.bind fun before => (few e (c (T.speaker e)) before.1).hasQueries.map fun output =>
      (before.1 ++ [T.announce e output], update before.2 (T.speaker e) output)

end Turns
end WalkingOut.Oracle
