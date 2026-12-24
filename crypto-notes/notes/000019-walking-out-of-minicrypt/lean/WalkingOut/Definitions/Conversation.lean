import WalkingOut.Definitions.KeyAgreement

/-!
# What all walks have in common

A walk consists of many *runs* and a majority vote. In a run, Bob sends requests and Alice answers them according to a
secret bit `a`. Bob follows a secret strategy, and ends with a guess `s` at her bit.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped Finset

/-! ## Bob's strategies -/

/-- The strategies Stop_j, Relay_j, Read and Dummy. -/
inductive Strategy
  | stop (j : ℕ)
  | relay (j : ℕ)
  | read
  | dummy
deriving DecidableEq

/-- What Bob sends in round `t`: the next `stair`, something `relayed` from Alice's last answer, or a copy of the
`top`. -/
def Strategy.sends {X : Type} (t : ℕ) (stair relayed top : X) : Strategy → X
  | .stop j => if t ≤ j then stair else top
  | .relay j => if t < j then stair else if t = j then relayed else top
  | .read | .dummy => stair

/-- Bob guesses 1 after a stop and 0 after a relay. Otherwise he has gone to the bottom, and his guess is `z`. -/
def Strategy.guess (z : Bool) : Strategy → Bool
  | .stop _ => true
  | .relay _ => false
  | .read | .dummy => z

/-- Each of `m` steps contributes one stop above it, one stop below it and two relays. -/
def stopsAndRelays (m : ℕ) : List Strategy :=
  (List.range m).flatMap fun j => [.stop j, .stop (j + 1), .relay (j + 1), .relay (j + 1)]

/-- A plan is a position in the list that consists of one Read and the strategies `l`. Bob draws it uniformly, so the
weight of a strategy is the number of times that it is listed. -/
abbrev Plan (l : List Strategy) : Type := Fin (l.length + 1)

/-- The strategy at that position. -/
def Plan.strategy {l : List Strategy} (p : Plan l) : Strategy := (Strategy.read :: l).get p

/-! ## One run -/

/-- A conversation of `r` rounds. Alice holds a bit and coins in `A`, and Bob holds coins in `B`. He opens with a
message in `I`. In each round he sends a request in `Q`, and she returns an answer in `R`. The argument in `Option R` is
the last answer that he has received. -/
structure Conversation (r : ℕ) (A B I Q R : Type) where
  opening : B → I
  request : Fin r → B × Option R → Q
  answer : Fin r → (Bool × A) × I × Q → R
  guess : B × Option R → Bool

/-- The round before `t`. -/
def before {r : ℕ} (t : Fin r) : Fin r := ⟨t.val - 1, by omega⟩

/-- Everything that is sent in a run: the opening, and each round's request and answer. -/
abbrev Transcript (r : ℕ) (I Q R : Type) : Type := I × (Fin r → Q × R)

variable {r : ℕ} {A B I Q R V : Type}

namespace Conversation
variable (C : Conversation r A B I Q R)

/-- Alice's last answer after `t` rounds. -/
def lastAnswer (a : Bool × A) (b : B) : ℕ → Option R
  | 0 => none
  | t + 1 =>
    if h : t < r then some (C.answer ⟨t, h⟩ (a, C.opening b, C.request ⟨t, h⟩ (b, lastAnswer a b t))) else none

/-- The transcript of a run with the coins `a` and `b`, Alice's bit, and Bob's guess. -/
def play (a : Bool × A) (b : B) : Outcome (Transcript r I Q R) where
  view := (C.opening b, fun t =>
    let y := C.request t (b, C.lastAnswer a b t)
    (y, C.answer t (a, C.opening b, y)))
  alice := a.1
  bob := C.guess (b, C.lastAnswer a b r)

/-- One run, with uniform and independent coins. -/
def run [Finite A] [Nonempty A] [Finite B] [Nonempty B] : Law (Outcome (Transcript r I Q R)) :=
  law fun coins : (Bool × A) × B => C.play coins.1 coins.2

/-- The coins and the messages have at most `T` bits, and every step of either party has a circuit of size `T`. -/
structure Sized [Bits A] [Bits B] [Bits I] [Bits Q] [Bits R] (T : ℕ) : Prop where
  short : len A + len B + len I + len Q + len R ≤ T
  opening : HasCirc C.opening T
  request : ∀ t, HasCirc (C.request t) T
  answer : ∀ t, HasCirc (C.answer t) T
  guess : HasCirc C.guess T

end Conversation

/-! ## A session -/

/-- The end of a session. Bob has the key bit `κ`, and sends `b = κ ⊕ s` for each run. Alice outputs 1 if `b ⊕ a = 1` in
more than half of the runs. -/
def tally {N : ℕ} (κ : Bool) (runs : Fin N → Outcome V) : Outcome (Fin N → V × Bool) where
  view i := ((runs i).view, κ ^^ (runs i).bob)
  alice := N < 2 * #{i | (κ ^^ (runs i).bob) ^^ (runs i).alice}
  bob := κ

/-- A session of `N` independent runs, with a uniform key bit. Runs of `r` rounds, carried out in parallel, make
`2r + 1` messages. -/
def majorityVote (run : Law (Outcome V)) (N : ℕ) : Law (Outcome (Fin N → V × Bool)) :=
  (unif Bool).bind fun κ => (run.iid (Fin N)).map (tally κ)

/-- The session of `N` runs is carried out by a protocol of `m` messages and size `T`. The parties' secrets are uniform
draws of Bob's key bit and their coins for all the runs. -/
def Conversation.RunsAsProtocol [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Bits A] [Bits B] [Bits I] [Bits Q]
    [Bits R] (C : Conversation r A B I Q R) (N m T : ℕ) : Prop :=
  ∃ (w : ℕ) (P : Protocol (Bool × (Fin N → B)) (Fin N → Bool × A) (Str w) F2),
    P.messages = m ∧ HasSize noGates P T ∧ Implements (execution P) (majorityVote C.run N) 0

end WalkingOut
