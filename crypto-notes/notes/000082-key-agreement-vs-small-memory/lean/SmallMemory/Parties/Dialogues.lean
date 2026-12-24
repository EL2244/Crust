import SmallMemory.Definitions.Construction
import Shared.Probability.Basic

/-!
# Dialogues

A more comfortable way to write a streaming protocol. The memories and the words are of any types, the players know the number of
the round, and in each round they may query the hash many times. `Simulation` and `Compile` turn a dialogue into a
`StreamingProtocol`.
-/

noncomputable section
namespace SmallMemory.Parties
open Cryptography

/-- A party with a memory in `S`, who says and hears words in `W`. -/
structure Player (n : ℕ) (W S : Type) where
  /-- The number of coins that it tosses in each round. -/
  coins : ℕ
  start : S
  /-- What it works out with the hash at the beginning of a round. What it works out after the last round is its key. -/
  think : Hash n → (round : ℕ) → S → Output n
  /-- Its word, if it is the speaker. -/
  say : (round : ℕ) → S → (thought : Output n) → W
  /-- Its next memory. -/
  hear : (round : ℕ) → S → (thought : Output n) → W → Str coins → S

structure Dialogue (n : ℕ) (W A B : Type) where
  alice : Player n W A
  bob : Player n W B
  rounds : ℕ
  aliceSpeaks : ℕ → Bool

namespace Dialogue
variable {n : ℕ} {W A B : Type} (D : Dialogue n W A B) (H : Hash n)

/-- Both players' coins for all the rounds. -/
abbrev Coins := Fin D.rounds → Str D.alice.coins × Str D.bob.coins

/-- The word of round `r`, when the memories are `s`. -/
def speak (r : ℕ) (s : A × B) : W :=
  if D.aliceSpeaks r then D.alice.say r s.1 (D.alice.think H r s.1) else D.bob.say r s.2 (D.bob.think H r s.2)

/-- One round. -/
def next (r : ℕ) (s : A × B) (c : Str D.alice.coins × Str D.bob.coins) : A × B :=
  (D.alice.hear r s.1 (D.alice.think H r s.1) (D.speak H r s) c.1, D.bob.hear r s.2 (D.bob.think H r s.2) (D.speak H r s) c.2)

/-- The memories after `r` rounds. -/
def state (c : D.Coins) : ℕ → A × B
  | 0 => (D.alice.start, D.bob.start)
  | r + 1 => D.next H r (state c r) (if h : r < D.rounds then c ⟨r, h⟩ else 0)

/-- The words of the first `r` rounds. -/
def said (c : D.Coins) (r : ℕ) : List W := (List.range r).map fun i => D.speak H i (D.state H c i)

def outcome (c : D.Coins) : Outcome (List W) (Output n) where
  transcript := D.said H c D.rounds
  aliceKey := D.alice.think H D.rounds (D.state H c D.rounds).1
  bobKey := D.bob.think H D.rounds (D.state H c D.rounds).2

def run : KeyAgreement (Input n) (Output n) (List W) := fun H => law (D.outcome H)

/-- The past does not depend on the coins of the future. -/
theorem state_update (c : D.Coins) {r : ℕ} {i : Fin D.rounds} (le : r ≤ i) (x) :
    D.state H (Function.update c i x) r = D.state H c r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have lt : r < D.rounds := by omega
    have ne : (⟨r, lt⟩ : Fin D.rounds) ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt le)
    rw [state, state, ih (by omega), dite_eq_left lt, dite_eq_left lt, Function.update_of_ne ne]

theorem said_update (c : D.Coins) (i : Fin D.rounds) (x) : D.said H (Function.update c i x) i = D.said H c i :=
  List.map_congr_left fun r hr => by rw [D.state_update H c (List.mem_range.1 hr).le]

end Dialogue

/-! ## Counting messages -/

/-- The number of times that the speaker has changed by time `T`. -/
abbrev changes (speaker : ℕ → Bool) (T : ℕ) : ℕ := Nat.count (fun t => speaker (t + 1) ≠ speaker t) T

/-- Slowing a conversation down adds no messages. -/
theorem changes_div (f : ℕ → Bool) (K T : ℕ) : changes (fun t => f (t / K)) T = changes f (T / K) := by
  induction T with
  | zero => simp
  | succ T ih => by_cases h : K ∣ T + 1 <;> simpa [changes, Nat.count_succ, Nat.succ_div, h] using ih

end SmallMemory.Parties
