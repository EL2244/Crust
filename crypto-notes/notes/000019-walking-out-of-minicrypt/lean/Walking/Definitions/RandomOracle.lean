/-! # Key agreement relative to a random oracle

Only queries are counted here, so parties and eavesdroppers are decision trees and not circuits. The oracle is a
function from a finite set `Q` of queries to a finite set `A` of answers. Messages lie in `M`, keys in `K`, and the
coins of Alice and Bob in `RA` and `RB`. Probabilities are rational. -/
namespace QueryModel
open Classical

/-! ## Finite sums -/

/-- A finite type, given by a list of all its elements without repetition. -/
class Enum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems

/-- The sum of `φ` over a list. -/
def lsum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, φ => φ a + lsum l φ

/-- The product of `φ` over a list. -/
def lprod {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 1
  | a :: l, φ => φ a * lprod l φ

/-- The sum of `φ` over a finite type. -/
def total {α : Type} [Enum α] (φ : α → Rat) : Rat := lsum Enum.elems φ

/-- The indicator of `p`. -/
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

/-! ## Algorithms and protocols -/

/-- An algorithm with an oracle: it returns a value, or asks a query and continues with the answer. -/
inductive QueryTree (Q A α : Type) where
  | ret : α → QueryTree Q A α
  | ask : Q → (A → QueryTree Q A α) → QueryTree Q A α

/-- The output when the oracle is `H`. -/
def QueryTree.run {Q A α : Type} (H : Q → A) : QueryTree Q A α → α
  | .ret x => x
  | .ask q k => (k (H q)).run H

/-- The queries and answers when the oracle is `H`, in order. -/
def QueryTree.log {Q A α : Type} (H : Q → A) : QueryTree Q A α → List (Q × A)
  | .ret _ => []
  | .ask q k => (q, H q) :: (k (H q)).log H

/-- A party sees its coins, the messages so far, and its own earlier queries and answers.
It may query the oracle any number of times for each message, and again before its output. -/
structure Party (Q A M K R : Type) where
  speak : R → List M → List (Q × A) → QueryTree Q A M
  output : R → List M → List (Q × A) → QueryTree Q A K

/-- A protocol between two parties. -/
structure Protocol (Q A M K RA RB : Type) where
  /-- The number of messages. -/
  rounds : Nat
  alice : Party Q A M K RA
  bob : Party Q A M K RB

/-- The messages so far, and the queries and answers of each party. -/
structure State (Q A M : Type) where
  msgs : List M
  logA : List (Q × A)
  logB : List (Q × A)

namespace Protocol
variable {Q A M K RA RB : Type} (P : Protocol Q A M K RA RB) (a : RA) (b : RB) (H : Q → A)

/-- The state after `i` messages, for coins `a` and `b` and the oracle `H`. Alice speaks first. -/
def state : Nat → State Q A M
  | 0 => ⟨[], [], []⟩
  | i + 1 =>
    let c := state i
    if i % 2 = 0 then
      let t := P.alice.speak a c.msgs c.logA
      ⟨c.msgs ++ [t.run H], c.logA ++ t.log H, c.logB⟩
    else
      let t := P.bob.speak b c.msgs c.logB
      ⟨c.msgs ++ [t.run H], c.logA, c.logB ++ t.log H⟩

/-- The state after the last message. -/
def final : State Q A M := P.state a b H P.rounds
/-- What Eve sees. -/
def transcript : List M := (P.final a b H).msgs
/-- The computations with which Alice and Bob derive their keys. -/
def outA : QueryTree Q A K := P.alice.output a (P.final a b H).msgs (P.final a b H).logA
def outB : QueryTree Q A K := P.bob.output b (P.final a b H).msgs (P.final a b H).logB
/-- The keys of Alice and Bob. -/
def keyA : K := (P.outA a b H).run H
def keyB : K := (P.outB a b H).run H
/-- The numbers of queries that Alice and Bob ask in the whole execution. -/
def costA : Nat := ((P.final a b H).logA ++ (P.outA a b H).log H).length
def costB : Nat := ((P.final a b H).logB ++ (P.outB a b H).log H).length
end Protocol

/-! ## The random oracle -/

/-- Independent coins for Alice and Bob, and an independent answer for each query, each with its own distribution. -/
structure Randomness (Q A RA RB : Type) [Enum A] [Enum RA] [Enum RB] where
  coinA : RA → Rat
  coinB : RB → Rat
  answer : Q → A → Rat
  coinA_nonneg : ∀ a, 0 ≤ coinA a
  coinB_nonneg : ∀ b, 0 ≤ coinB b
  answer_nonneg : ∀ q y, 0 ≤ answer q y
  coinA_total : total coinA = 1
  coinB_total : total coinB = 1
  answer_total : ∀ q, total (answer q) = 1

/-- The probability of an event, over the coins of both parties and the oracle. -/
noncomputable def Randomness.Pr {Q A RA RB : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]
    (D : Randomness Q A RA RB) (p : RA → RB → (Q → A) → Prop) : Rat :=
  total fun a => total fun b => total fun H =>
    D.coinA a * D.coinB b * lprod Enum.elems (fun q => D.answer q (H q)) * ind (p a b H)

/-! ## Breaking a protocol -/

/-- The protocol is *broken with loss* `γ` by `N` queries. Eve is deterministic, sees only the transcript, and asks
at most `N` queries whatever the transcript and the oracle are. She outputs Bob's key with at least the probability
that Alice does, minus `γ`. -/
def Broken {Q A M K RA RB : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]
    (D : Randomness Q A RA RB) (P : Protocol Q A M K RA RB) (N : Nat) (γ : Rat) : Prop :=
  ∃ eve : List M → QueryTree Q A K,
    (∀ x H, ((eve x).log H).length ≤ N) ∧
    D.Pr (fun a b H => P.keyA a b H = P.keyB a b H) - γ
      ≤ D.Pr (fun a b H => (eve (P.transcript a b H)).run H = P.keyB a b H)

end QueryModel
