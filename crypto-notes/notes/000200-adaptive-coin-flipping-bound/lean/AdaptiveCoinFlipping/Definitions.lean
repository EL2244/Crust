import Shared.Probability.Definitions

/-!
# Coin flipping in the full-information model

The model at the start of Section 4, and the protocols that the introduction uses as examples. There are `n` players,
their messages have type `M`, and the outcome is heads (`true`) or tails (`false`). A `Law` is a probability
distribution with finite support.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Filter

/-! ## Protocols and adversaries -/

/-- A protocol is a tree, whose nodes are the partial transcripts. A player may speak any number of times. -/
inductive Protocol (n : ℕ) (M : Type)
  /-- The protocol is over, and its outcome is `b`. -/
  | output (b : Bool)
  /-- Player `i` broadcasts a message `a`, which is drawn from `μ` if `i` is honest. Then `next a` follows. -/
  | message (i : Fin n) (μ : Law M) (next : M → Protocol n M)

/-- An adaptive adversary. It acts on the transcript `h` so far, with no limit on its computing power.
It is deterministic, which loses nothing: see `CoinsDoNotHelp`. -/
structure Adversary (n : ℕ) (M : Type) where
  /-- The players it has corrupted once it has heard `h`, and before the next message is sent. -/
  corrupted : List M → Finset (Fin n)
  /-- A corrupted player stays corrupted. -/
  stays_corrupted : ∀ h a, corrupted h ⊆ corrupted (h ++ [a])
  /-- The message it sends after `h`, if the next speaker is corrupted. -/
  send : List M → M

variable {n : ℕ} {M R : Type}

/-- The adversary never corrupts more than `k` players. Asking this of every `h` costs it nothing, since it need not
corrupt anyone new after a transcript that cannot occur. -/
def Adversary.CorruptsAtMost (A : Adversary n M) (k : ℝ) : Prop := ∀ h, (A.corrupted h).card ≤ k

/-- The adversary that corrupts nobody, so that the protocol runs honestly. -/
def Adversary.idle [Nonempty M] : Adversary n M where
  corrupted _ := ∅
  stays_corrupted _ _ := subset_rfl
  send _ := Classical.ofNonempty

namespace Protocol

/-- The distribution of the outcome when `A` attacks the protocol. The transcript so far is `h`, at first empty. -/
def outcome (P : Protocol n M) (A : Adversary n M) (h : List M := []) : Law Bool :=
  match P with
  | output b => pure b
  | message i μ next =>
    (if i ∈ A.corrupted h then pure (A.send h) else μ).bind fun a => (next a).outcome A (h ++ [a])

/-- The adversary sends only messages that an honest player might have sent. So the children of a node are, in
effect, the support of its `μ`, and the tree is finite. -/
def Allows (P : Protocol n M) (A : Adversary n M) (h : List M := []) : Prop :=
  match P with
  | output _ => True
  | message i μ next => (i ∈ A.corrupted h → A.send h ∈ μ.support) ∧ ∀ a ∈ μ.support, (next a).Allows A (h ++ [a])

/-- With at most `k` adaptive corruptions, the outcome can be made `b` with probability at least `p`. -/
def CanForce (P : Protocol n M) (k : ℝ) (b : Bool) (p : ℝ) : Prop :=
  ∃ A, P.Allows A ∧ A.CorruptsAtMost k ∧ p ≤ (P.outcome A).mass b

end Protocol

/-- A family of protocols withstands `k n` corruptions if, whatever the adversary does with them, the probability of
each outcome stays bounded away from 0 as `n` grows. -/
def Withstands {M : ℕ → Type} (P : ∀ n, Protocol n (M n)) (k : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ A, (P n).Allows A → A.CorruptsAtMost (k n) → ∀ b, c ≤ ((P n).outcome A).mass b

/-! ## Rounds, majority, the veto and elected leaders -/

/-- The listed players speak in turn, player `i` according to `μ i`. What follows depends on their messages. -/
def Protocol.inTurn (μ : Fin n → Law M) : List (Fin n) → (List M → Protocol n M) → Protocol n M
  | [], next => next []
  | i :: others, next => message i (μ i) fun a => inTurn μ others fun rest => next (a :: rest)

/-- A round, in which every player speaks once. By the usual convention, the adversary can hear part of the round and
then corrupt a player who has yet to speak. -/
def Protocol.round (μ : Fin n → Law M) (next : List M → Protocol n M) : Protocol n M :=
  inTurn μ (List.finRange n) next

/-- Each player in `waiting` speaks once, according to `μ`, and the transcript determines who is next. The outcome is
`f` of the messages, listed as they are sent. Majority and the veto take this form once an adversary has decided
how to order the speakers. -/
def Protocol.InSomeOrder (P : Protocol n M) (μ : Law M) (f : List M → Bool) (waiting : Finset (Fin n) := .univ) :
    Prop :=
  match P with
  | output b => waiting = ∅ ∧ b = f []
  | message i ν next =>
    i ∈ waiting ∧ ν = μ ∧ ∀ a, (next a).InSomeOrder μ (fun rest => f (a :: rest)) (waiting.erase i)

/-- Every player votes at random, and the outcome is heads if more than half of the votes are. -/
def majority (n : ℕ) : Protocol n Bool :=
  .round (fun _ => coin (1 / 2)) fun votes => .output (n < 2 * votes.count true)

/-- Every player announces a veto with probability `(ln 2) / n`, and the outcome is heads if nobody does. -/
def veto (n : ℕ) : Protocol n Bool :=
  .round (fun _ => coin (Real.log 2 / n)) fun vetoes => .output (vetoes.count true = 0)

/-- Run any protocol as an election, ignoring its outcome. Its transcript determines a leader, who tosses the coin by
sending a message `a` drawn from `toss`. The outcome is `side a`. -/
def leaderTosses (toss : Law M) (side : M → Bool) : (election : Protocol n M) → (leader : List M → Fin n) → Protocol n M
  | .output _, leader => .message (leader []) toss fun a => .output (side a)
  | .message i μ next, leader => .message i μ fun a => leaderTosses toss side (next a) fun rest => leader (a :: rest)

/-! ## Players who keep private coins -/

/-- A protocol in which every player holds private coins of type `R`, tossed once at the start. -/
inductive PrivateCoinProtocol (n : ℕ) (M R : Type)
  /-- The protocol is over, and its outcome is `b`. -/
  | output (b : Bool)
  /-- Player `i` broadcasts a message `a`, which is `f` of its coins if `i` is honest. Then `next a` follows. -/
  | message (i : Fin n) (f : R → M) (next : M → PrivateCoinProtocol n M R)

/-- The final transcript and the outcome, when player `i` holds the coins `r i`. The adversary never sees them. -/
def PrivateCoinProtocol.run (P : PrivateCoinProtocol n M R) (A : Adversary n M) (r : Fin n → R) (h : List M := []) :
    List M × Bool :=
  match P with
  | output b => (h, b)
  | message i f next =>
    let a := if i ∈ A.corrupted h then A.send h else f (r i)
    (next a).run A r (h ++ [a])

end AdaptiveCoinFlipping
