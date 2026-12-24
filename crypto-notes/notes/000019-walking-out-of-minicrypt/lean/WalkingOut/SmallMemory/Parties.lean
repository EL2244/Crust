import WalkingOut.Runs.Layouts
import WalkingOut.SmallMemory.Forgetful

/-!
# Parties who keep a state

It is easier to describe two parties round by round, and to let each keep a state of any type. If the states are strings
of `m` bits, such parties are forgetful in the sense of Proposition 8.7. Nothing here is about codes.
-/

noncomputable section
namespace WalkingOut.InSequence
open Complexity Cryptography

/-- Where things stand after a round: Bob's message and Alice's, and the state that each of them keeps. -/
structure Position (M SB SA : Type) where
  messages : M × M
  bob : SB
  alice : SA

/-- Two parties with states in `SB` and `SA`. In round `r`, first Bob and then Alice reads the last message, the party's
own state and fresh coins from `C`, and gives a message and a new state. Each key is a function of the last state. -/
structure Parties (C M SB SA : Type) where
  start : Position M SB SA
  bob : ℕ → M × SB × C → M × SB
  alice : ℕ → M × SA × C → M × SA
  bobKey : SB → Bool
  aliceKey : SA → Bool

namespace Parties
variable {C M SB SA : Type} {m n T U : ℕ}

section
variable (P : Parties C M SB SA)

/-- Round `r`, when the coins of turn `i` are `ω i`. -/
def next (ω : ℕ → C) (r : ℕ) (now : Position M SB SA) : Position M SB SA :=
  let bob := P.bob r (now.messages.2, now.bob, ω (2 * r))
  let alice := P.alice r (bob.1, now.alice, ω (2 * r + 1))
  { messages := (bob.1, alice.1), bob := bob.2, alice := alice.2 }

/-- The position after `r` rounds. -/
def after (ω : ℕ → C) : ℕ → Position M SB SA
  | 0 => P.start
  | r + 1 => P.next ω r (after ω r)

/-- The messages of `n` rounds, and the two keys. -/
def outcome (n : ℕ) (ω : ℕ → C) : Outcome (Fin n → M × M) where
  view r := (P.after ω (r + 1)).messages
  alice := P.aliceKey (P.after ω n).alice
  bob := P.bobKey (P.after ω n).bob

/-- A session of `n` rounds. -/
def run [Finite C] [Nonempty C] (n : ℕ) : Law (Outcome (Fin n → M × M)) := (coinsOfTurns C (2 * n)).map (P.outcome n)

variable [Bits C] [Bits M] [Bits SB] [Bits SA]

/-- Every turn has a circuit of size `T`. -/
structure HasCircuits (T : ℕ) : Prop where
  bob : ∀ r, HasCirc (P.bob r) T
  alice : ∀ r, HasCirc (P.alice r) T

variable {P} in
theorem HasCircuits.mono (h : P.HasCircuits T) (le : T ≤ U) : P.HasCircuits U :=
  ⟨fun r => (h.bob r).mono le, fun r => (h.alice r).mono le⟩

end

/-! ## States of `m` bits -/

variable (P : Parties C M (Str m) (Str m))

/-- The same parties, turn by turn. -/
abbrev toForgetful (n : ℕ) : Forgetful m C M where
  messages := 2 * n
  turn i := fun (sent, rest) => (if Even i then P.bob else P.alice) (i / 2)
    (if later : 0 < i then sent ⟨i - 1, by omega⟩ else P.start.messages.2, rest)
  aliceKey := fun (_, kept) => P.aliceKey kept
  bobKey := fun (_, kept) => P.bobKey kept

/-- The message of turn `i`. -/
def said (ω : ℕ → C) (i : ℕ) : M :=
  if Even i then (P.after ω (i / 2 + 1)).messages.1 else (P.after ω (i / 2 + 1)).messages.2

/-- The state of its sender before that turn. -/
def held (ω : ℕ → C) (i : ℕ) : Str m := if Even i then (P.after ω (i / 2)).bob else (P.after ω (i / 2)).alice

/-- Each turn sends its message, and leaves the state that its sender holds two turns later. -/
theorem turn_toForgetful (ω : ℕ → C) (i : ℕ) :
    (P.toForgetful n).turn i (fun l => P.said ω l, P.held ω i, ω i) = (P.said ω i, P.held ω (i + 2)) := by
  have half (r : ℕ) : (2 * r + 1) / 2 = r := by omega
  obtain ⟨r, rfl | rfl⟩ := i.even_or_odd'
  · have heard : (if 0 < 2 * r then P.said ω (2 * r - 1) else P.start.messages.2) = (P.after ω r).messages.2 := by
      cases r <;> simp [said, after, Nat.mul_succ, half]
    simp only [dite_eq_ite, heard]
    simp [said, held, after, next, Nat.even_add]
  · simp [said, held, after, next, Nat.even_add, half]

/-- The messages of `n` rounds, one after another. -/
def inTurn (rounds : Fin n → M × M) (i : Fin (2 * n)) : M :=
  if Even i.val then (rounds ⟨i / 2, by omega⟩).1 else (rounds ⟨i / 2, by omega⟩).2

variable [Bits M]

theorem isLayout_inTurn : IsLayout (inTurn : (Fin n → M × M) → _) where
  wires := by fun_prop [inTurn]
  places
    | ⟨r, .inl p⟩ => ⟨⟨⟨2 * r, by omega⟩, p⟩, fun _ => congrArg (bit p) (by simp [inTurn])⟩
    | ⟨r, .inr p⟩ => ⟨⟨⟨2 * r + 1, by omega⟩, p⟩, fun _ => congrArg (bit p) (by simp [inTurn, Nat.mul_add_div])⟩

/-- If both parties start with zeros, the two descriptions give the same session. -/
theorem toForgetful_implements [Finite C] [Nonempty C] (blank : P.start.bob = 0 ∧ P.start.alice = 0) (n : ℕ) :
    Implements (P.toForgetful n).run (P.run n) 0 := by
  refine isLayout_inTurn.implements (.of_eq ?_ le_rfl)
  rw [Forgetful.run, Forgetful.after_eq_map]
  refine (coinsOfTurns C (2 * n)).map_congr fun ω => ?_
  have half : (2 * n + 1) / 2 = n := by omega
  simp [(P.toForgetful n).afterWith_eq (held := P.held ω) blank (P.turn_toForgetful ω), said, held, outcome, inTurn,
    funext_iff, half]

/-- Picking out the last message takes no gates. -/
theorem toForgetful_sized [Bits C] (short : len M ≤ T) (turns : P.HasCircuits T) (aliceKey : HasCirc P.aliceKey T)
    (bobKey : HasCirc P.bobKey T) : (P.toForgetful n).Sized T := by
  refine ⟨short, fun i _ => ?_, aliceKey.comp_proj IsProj.id.snd, bobKey.comp_proj IsProj.id.snd⟩
  have turn : HasCirc ((if Even i then P.bob else P.alice) (i / 2)) T := by
    split_ifs
    exacts [turns.bob _, turns.alice _]
  exact turn.comp_proj (.prodMk (by split_ifs <;> fun_prop) IsProj.id.snd)

end Parties
end WalkingOut.InSequence
