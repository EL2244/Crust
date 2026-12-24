import AaronsonAmbainis.Definitions.ProductSpaces

/-!
# Quantum protocols with classical communication

This is the model of Section 10. Alice and Bob have private quantum registers, query an oracle `H : Ω` and send each
other classical messages. They may start in mixed states and may measure whenever they like.

States are density matrices. The state that goes with a classical outcome is not normalized: its trace is the probability
of that outcome.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker

variable {Ω : ProductSpace} {O : QuantumAccess Ω}

/-! ## What a party does on its own -/

/-- A computation on a query register and a workspace `W`, which ends with a classical result in `Out`. -/
inductive Procedure (O : QuantumAccess Ω) (W Out : Type) [Fintype W] [DecidableEq W] : Type
  | result (o : Out)
  /-- Any operation without the oracle, given by its Kraus operators. The party sees the outcome `e`. Unitary gates,
  measurements, coin tosses and the erasure of a register all have this form. -/
  | operate {n : ℕ} (K : Fin n → Op (O.Query × W)) (complete : ∑ e, (K e)ᴴ * K e = 1)
      (next : Fin n → Procedure O W Out)
  /-- A query in superposition. -/
  | query (next : Procedure O W Out)
  /-- A classical query: the register that holds the position is measured first. -/
  | classicalQuery (next : Ω.Coord → Procedure O W Out)

/-- The state `K ρ K†`. -/
def conjugate {R S : Type} [Fintype R] (K : Matrix S R ℂ) (ρ : Op R) : Op S := K * ρ * Kᴴ

namespace Procedure
variable {W Out : Type} [Fintype W] [DecidableEq W]

open Classical in
/-- `p.run H o ρ` is the state in which `p`, started in `ρ` with the oracle `H`, ends with the result `o`. -/
def run (H : Ω) (o : Out) : Procedure O W Out → Op (O.Query × W) → Op (O.Query × W)
  | result o', ρ => if o' = o then ρ else 0
  | operate K _ next, ρ => ∑ e, (next e).run H o (conjugate (K e) ρ)
  | query next, ρ => next.run H o (conjugate (O.oracle H ⊗ₖ (1 : Op W)) ρ)
  | classicalQuery next, ρ =>
      ∑ i, (next i).run H o (conjugate (O.oracle H ⊗ₖ (1 : Op W) * proj fun r : O.Query × W => r.1.1 = i) ρ)

/-- The same procedure with a counter, which starts at `n` and goes up by one with every query. Its last value is attached
to the result. -/
def counted : Procedure O W Out → ℕ → Procedure O W (Out × ℕ)
  | result o, n => result (o, n)
  | operate K complete next, n => operate K complete fun e => (next e).counted n
  | query next, n => query (next.counted (n + 1))
  | classicalQuery next, n => classicalQuery fun i => (next i).counted (n + 1)

/-- All the queries are classical. The computation between them may be quantum. -/
def QueriesAreClassical : Procedure O W Out → Prop
  | result _ => True
  | operate _ _ next => ∀ e, (next e).QueriesAreClassical
  | query _ => False
  | classicalQuery next => ∀ i, (next i).QueriesAreClassical

end Procedure

/-! ## Conversations -/

/-- The parties, with workspaces `A` and `B`, take turns to run a procedure and send its result. What happens next
depends on the messages so far. In the end each party runs a procedure to get its private output. -/
inductive Conversation (O : QuantumAccess Ω) (A B Message OutA OutB : Type)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] : Type
  | aliceSends (p : Procedure O A Message) (next : Message → Conversation O A B Message OutA OutB)
  | bobSends (p : Procedure O B Message) (next : Message → Conversation O A B Message OutA OutB)
  | finish (alice : Procedure O A OutA) (bob : Procedure O B OutB)

namespace Conversation
variable {A B Message OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `c.run H a b t ρ` is the joint state in which `c`, started in `ρ` with the oracle `H`, ends with the transcript `t`
and the outputs `a` and `b`. -/
def run (H : Ω) (a : OutA) (b : OutB) : Conversation O A B Message OutA OutB → List Message →
    Op ((O.Query × A) × (O.Query × B)) → Op ((O.Query × A) × (O.Query × B))
  | aliceSends p next, m :: t, ρ => (next m).run H a b t (onLeft (p.run H m) ρ)
  | bobSends p next, m :: t, ρ => (next m).run H a b t (onRight (p.run H m) ρ)
  | finish alice bob, [], ρ => onRight (bob.run H b) (onLeft (alice.run H a) ρ)
  | _, _, _ => 0

/-- The same conversation with a counter of queries for each party. A party attaches the value of its counter to every message
that it sends and to its output. This only keeps the books: what the parties do next depends on the messages alone. -/
def counted : Conversation O A B Message OutA OutB → ℕ → ℕ → Conversation O A B (Message × ℕ) (OutA × ℕ) (OutB × ℕ)
  | aliceSends p next, nA, nB => aliceSends (p.counted nA) fun m => (next m.1).counted m.2 nB
  | bobSends p next, nA, nB => bobSends (p.counted nB) fun m => (next m.1).counted nA m.2
  | finish alice bob, nA, nB => finish (alice.counted nA) (bob.counted nB)

/-- All of Alice's queries are classical. -/
def AliceQueriesClassically : Conversation O A B Message OutA OutB → Prop
  | aliceSends p next => p.QueriesAreClassical ∧ ∀ m, (next m).AliceQueriesClassically
  | bobSends _ next => ∀ m, (next m).AliceQueriesClassically
  | finish alice _ => alice.QueriesAreClassical

end Conversation

/-! ## Protocols -/

/-- A conversation that starts in a product state, which does not depend on the oracle. -/
structure Protocol (O : QuantumAccess Ω) (OutA OutB : Type) : Type 1 where
  WorkA : Type
  WorkB : Type
  Message : Type
  [fintypeA : Fintype WorkA]
  [decidableEqA : DecidableEq WorkA]
  [fintypeB : Fintype WorkB]
  [decidableEqB : DecidableEq WorkB]
  [fintypeMessage : Fintype Message]
  startA : Op (O.Query × WorkA)
  startA_isDensity : IsDensity startA
  startB : Op (O.Query × WorkB)
  startB_isDensity : IsDensity startB
  conversation : Conversation O WorkA WorkB Message OutA OutB

namespace Protocol
variable {OutA OutB : Type}

attribute [instance] fintypeA decidableEqA fintypeB decidableEqB fintypeMessage

/-- The final joint state with the oracle `H`, the transcript `t` and the outputs `a` and `b`. -/
def finalState (P : Protocol O OutA OutB) (H : Ω) (t : List P.Message) (a : OutA) (b : OutB) :
    Op ((O.Query × P.WorkA) × (O.Query × P.WorkB)) :=
  P.conversation.run H a b t (P.startA ⊗ₖ P.startB)

/-- The probability, with the oracle `H`, that the transcript is `t`, Alice outputs `a` and Bob outputs `b`. -/
def prob (P : Protocol O OutA OutB) (H : Ω) (t : List P.Message) (a : OutA) (b : OutB) : ℝ :=
  (P.finalState H t a b).trace.re

/-- The final joint state when the queries are counted. Alice has made `a.2` of them in all, and Bob `b.2`. -/
def countedState (P : Protocol O OutA OutB) (H : Ω) (t : List (P.Message × ℕ)) (a : OutA × ℕ) (b : OutB × ℕ) :
    Op ((O.Query × P.WorkA) × (O.Query × P.WorkB)) :=
  (P.conversation.counted 0 0).run H a b t (P.startA ⊗ₖ P.startB)

/-- In every execution of positive probability, Alice makes at most `qA` queries and Bob at most `qB`. -/
def QueriesAtMost (P : Protocol O OutA OutB) (qA qB : ℕ) : Prop :=
  ∀ H t a b, 0 < (P.countedState H t a b).trace.re → a.2 ≤ qA ∧ b.2 ≤ qB

end Protocol

/-! ## A quantum last message -/

/-- The ending of a protocol `P` that has no outputs yet. Bob sends a quantum message and goes on to compute his key. Alice
measures the message together with her register to get hers. All of this may depend on the transcript. -/
structure LastMessage (P : Protocol O Unit Unit) (Key : Type) [Fintype Key] : Type 1 where
  Register : Type
  [fintype : Fintype Register]
  [decidableEq : DecidableEq Register]
  /-- The channel by which Bob turns his register into the message and the register that he keeps. For example, he can
  send a part of it and put a blank in its place. -/
  send : List P.Message → Op (O.Query × P.WorkB) → Op (Register × (O.Query × P.WorkB))
  send_isChannel : ∀ t, IsChannel (send t)
  /-- What Bob does after he has sent the message. He may still make queries. -/
  bobKey : List P.Message → Procedure O P.WorkB Key
  /-- Alice's measurement, which does not depend on the oracle. -/
  decode : List P.Message → Key → Op ((O.Query × P.WorkA) × Register)
  decode_isPOVM : ∀ t, IsPOVM (decode t)

namespace LastMessage
variable {P : Protocol O Unit Unit} {Key : Type} [Fintype Key]

attribute [instance] fintype decidableEq

/-- The probability, with the oracle `H`, that the transcript is `t`, Alice outputs `a` and Bob outputs `b`, if `transit`
is applied to the last message on its way. Without an attacker, `transit` is the identity. The three registers are Alice's,
the message and Bob's, in this order. -/
def prob (M : LastMessage P Key) (transit : Op M.Register → Op M.Register) (H : Ω) (t : List P.Message) (a b : Key) : ℝ :=
  let sent := onRight (M.send t) (P.finalState H t () ())
  let arrived := onRight (onLeft transit) sent
  let bobHasKey := onRight (onRight ((M.bobKey t).run H b)) arrived
  expectation (M.decode t a) (onRight traceRight bobHasKey)

/-- In every execution of positive probability, Alice makes at most `qA` queries and Bob at most `qB`. Bob's counter
runs on from `b.2` to `k.2` while he computes his key. -/
def QueriesAtMost (M : LastMessage P Key) (qA qB : ℕ) : Prop :=
  ∀ H t a b k,
    let sent := onRight (M.send (t.map Prod.fst)) (P.countedState H t a b)
    let bobHasKey := onRight (onRight (((M.bobKey (t.map Prod.fst)).counted b.2).run H k)) sent
    0 < bobHasKey.trace.re → a.2 ≤ qA ∧ k.2 ≤ qB

end LastMessage
end AaronsonAmbainis
