import PlantedClique.Machines.Feasible

/-!
# Parties without randomness

Once its coins are fixed, a party follows a *script*. The conversation of two scripts has only one possible course. One
machine can work it out by playing both parts, and each party can recompute its own state from what it has heard.
-/

noncomputable section

namespace PlantedClique.Machines

open Complexity

section

variable {I S T X Y : Type} {k R : ℕ}

/-! ## Counting down -/

/-- Start from `s`, and apply the steps `R - 1, R - 2, …, k`. This is the state when `k` of `R` rounds are left. -/
def countdown (step : ℕ → S → S) (s : S) (R k : ℕ) : S := (List.range' k (R - k)).foldr step s

@[simp] theorem countdown_self (step : ℕ → S → S) (s : S) : countdown step s R R = s := by simp [countdown]

theorem countdown_of_lt (step : ℕ → S → S) (s : S) (lt : k < R) :
    countdown step s R k = step k (countdown step s R (k + 1)) := by
  rw [countdown, show R - k = R - (k + 1) + 1 by omega]
  rfl

/-! ## Two scripts -/

/-- A party with no input and no randomness. Its states are in `S` and its output is in `X`. -/
structure Script (I S X : Type) where
  /-- The first state. -/
  start : S
  /-- The message, given the number of the round and the state. -/
  say : ℕ → S → I → Bool
  /-- The next state, given the same and the message of the other party. -/
  next : ℕ → S → (I → Bool) → S
  /-- The output, given the last state. -/
  output : S → X

namespace Script

variable (A : Script I S X) (B : Script I T Y)

/-- The party that follows the script. -/
def party : Party I S Unit X where
  start _ := A.start
  speak t s := .pure (s, A.say t s)
  hear := A.next
  output := A.output

/-- The states of `A` and `B` in a conversation of `R` rounds, as a function of the number of rounds that are left. -/
def states (R : ℕ) : ℕ → S × T :=
  countdown (fun t (x, y) => (A.next t x (B.say t y), B.next t y (A.say t x))) (A.start, B.start) R

/-- The state of `A` alone. -/
def state (R k : ℕ) : S := (A.states B R k).1

/-- What `A` says to `B` in round `t`. -/
def said (R t : ℕ) : I → Bool := A.say t (A.state B R (t + 1))

/-- The transcript and the two outputs. -/
def play (R : ℕ) : Transcript I × X × Y :=
  (.ofRounds R (A.said B R) (B.said A R), A.output (A.state B R 0), B.output (B.state A R 0))

theorem state_self : A.state B R R = A.start := by simp [state, states]

/-- In round `k`, the state of `A` changes according to what `B` says. -/
theorem state_of_lt (lt : k < R) : A.state B R k = A.next k (A.state B R (k + 1)) (B.said A R k) := by
  have symmetric : B.states A R (k + 1) = (A.states B R (k + 1)).swap :=
    List.foldr_hom (init := (A.start, B.start)) Prod.swap fun _ _ => rfl
  rw [said, state.eq_1 B, symmetric]
  exact congrArg Prod.fst (countdown_of_lt _ _ lt)

/-- If both parties follow scripts, this is the only possible course of their conversation. -/
theorem converse_party (R : ℕ) : converse A.party B.party R () () = .pure (A.play B R) := by
  have last_rounds (k : ℕ) (le : k ≤ R) : talk A.party.toStrategy B.party.toStrategy k (A.state B R k) (B.state A R k) =
      .pure (.ofRounds k (A.said B R) (B.said A R), A.state B R 0, B.state A R 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      replace ih := ih (by omega)
      rw [A.state_of_lt B le, B.state_of_lt A le] at ih
      rw [Transcript.ofRounds_succ]
      exact congrArg (Law.map · fun (τ, states) => (τ.record k (A.said B R k) (B.said A R k), states)) ih
  have all_rounds := last_rounds R le_rfl
  rw [state_self, state_self] at all_rounds
  exact congrArg (Law.map · fun (τ, x, y) => (τ, A.output x, B.output y)) all_rounds

/-- The state in which `A` would be, had it heard `heard t` in each round `t`. -/
def replay (R : ℕ) (heard : ℕ → I → Bool) : ℕ → S := countdown (fun t s => A.next t s (heard t)) A.start R

/-- To recompute its state, a party needs only the messages that it has heard so far. -/
theorem replay_eq_state {heard : ℕ → I → Bool} (le : k ≤ R) (past : ∀ t, k ≤ t → t < R → heard t = B.said A R t) :
    A.replay R heard k = A.state B R k := by
  induction le using Nat.decreasingInduction with
  | self => simp [replay, state_self]
  | of_succ k lt ih =>
    rw [A.state_of_lt B lt, ← past k le_rfl lt, ← ih fun t later => past t (by omega)]
    exact countdown_of_lt _ _ lt

end Script

end

/-! ## Efficient scripts -/

variable {α : Type} {e : α → Tree} {R k : α → ℕ} {I S T X Y : α → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)]
  [∀ a, Coded (S a)] [∀ a, Coded (T a)] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- The script has short states, and each of its steps takes polynomial time. -/
structure Script.Efficient (e : α → Tree) (A : ∀ a, Script (I a) (S a) (X a)) : Prop where
  short : Bounded e S
  start : PTime e fun a => (A a).start
  say : PTime (ext e fun a => ℕ × S a) fun p => (A p.1).say p.2.1 p.2.2
  next : PTime (ext e fun a => ℕ × S a × (I a → Bool)) fun p => (A p.1).next p.2.1 p.2.2.1 p.2.2.2
  output : PTime (ext e S) fun p => (A p.1).output p.2

namespace Script.Efficient

variable {A : ∀ a, Script (I a) (S a) (X a)} {B : ∀ a, Script (I a) (T a) (Y a)}

theorem pull (h : Efficient e A) {β : Type} {e' : β → Tree} (φ : β → α) (hφ : PTree e' fun b => e (φ b)) :
    Efficient e' fun b => A (φ b) where
  short := h.short.pull φ hφ
  start := h.start.pull φ hφ
  say := h.say.pull _ (hφ.ext_map fun a => ℕ × S a)
  next := h.next.pull _ (hφ.ext_map fun a => ℕ × S a × (I a → Bool))
  output := h.output.pull _ (hφ.ext_map S)

/-- Playing both parts takes polynomial time, since all states are short. -/
theorem ptime_outputs (hA : Efficient e A) (hB : Efficient e B) (hR : PTime e R) :
    PTime e fun a => ((A a).play (B a) (R a)).2 := by
  cases hA
  cases hB
  simp only [play, state, states, countdown]
  ptime

end Script.Efficient

end PlantedClique.Machines
