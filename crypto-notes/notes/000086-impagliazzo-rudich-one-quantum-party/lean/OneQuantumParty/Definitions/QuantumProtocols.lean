import OneQuantumParty.Definitions.Protocols

/-!
# Protocols between two quantum machines (Remark 7.2)

This is the more general model of the black-box separation. Both parties have quantum computers, and each decides in
private how many queries to make before it speaks. The messages are still classical, and so may be a party's queries.
-/

noncomputable section
namespace OneQuantumParty
open Matrix Shared.Quantum

/-- A computation on the register `A`, with a classical result in `α`. The outcomes of its own measurements decide when
it stops. Anything else that it wants to remember is kept in the register. -/
inductive Computation (A α : Type) [Fintype A] [DecidableEq A] [Fintype α]
  /-- Measure. On the outcome `some a`, stop with the result `a`. On the outcome `none`, make a query and go on. -/
  | step (Φ : Option α → Op A → Op A) (valid : IsInstrument Φ) (next : Computation A α)
  /-- Measure, and stop with the outcome as the result. -/
  | last (Φ : α → Op A → Op A) (valid : IsInstrument Φ)

section
variable {A α : Type} [Fintype A] [DecidableEq A] [Fintype α]

/-- The number of queries in the worst case. -/
def Computation.queries : Computation A α → ℕ
  | .step _ _ next => next.queries + 1
  | .last .. => 0

/-- The state that is left after the result `a`, starting from `ρ`. Its trace is the probability of that result. -/
def Computation.run (query : Op A → Op A) : Computation A α → α → Op A → Op A
  | .step Φ _ next, a, ρ => Φ (some a) ρ + next.run query a (query (Φ none ρ))
  | .last Φ _, a, ρ => Φ a ρ

end

variable {X Y W M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype W] [DecidableEq W] [Fintype M] [Fintype K]

/-- A query is classical if the register that holds the point is first measured in the computational basis. -/
def classicalQuery (H : X → Y) (ρ : Op (Memory X Y W)) : Op (Memory X Y W) :=
  quantumQuery H (∑ x, proj (fun z : Memory X Y W => z.1.1 = x) * ρ * proj fun z : Memory X Y W => z.1.1 = x)

variable (X Y M K) in
/-- One party. What it computes may depend on the transcript so far. -/
structure Machine : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  start : Op (Memory X Y Work)
  start_isDensity : IsDensity start
  queriesClassically : Bool
  message : List M → Computation (Memory X Y Work) M
  key : List M → Computation (Memory X Y Work) K

attribute [instance] Machine.fintype Machine.decidableEq

/-- What one query of this machine does. -/
def Machine.query (A : Machine X Y M K) (H : X → Y) : Op (Memory X Y A.Work) → Op (Memory X Y A.Work) :=
  if A.queriesClassically then classicalQuery H else quantumQuery H

/-- No single computation makes more than `n` queries. This is weaker than a bound on their total. -/
def Machine.AtMost (A : Machine X Y M K) (n : ℕ) : Prop := ∀ t, (A.message t).queries ≤ n ∧ (A.key t).queries ≤ n

variable (X Y M K) in
/-- Two machines, with independent initial states, exchange some number of messages and then compute their keys. -/
structure QuantumProtocol : Type 1 where
  alice : Machine X Y M K
  bob : Machine X Y M K
  messages : ℕ
  /-- Who speaks next, given the transcript so far. -/
  speaker : List M → Party

namespace QuantumProtocol
variable (P : QuantumProtocol X Y M K)

open Classical in
/-- The probability of `E` when `r` messages remain after the transcript `t`, and the states are `ρ` and `σ`. -/
def probFrom (H : X → Y) (E : Event M K) : ℕ → List M → Op (Memory X Y P.alice.Work) → Op (Memory X Y P.bob.Work) → ℝ
  | r + 1, t, ρ, σ =>
    match P.speaker t with
    | .alice => ∑ m, probFrom H E r (t ++ [m]) ((P.alice.message t).run (P.alice.query H) m ρ) σ
    | .bob => ∑ m, probFrom H E r (t ++ [m]) ρ ((P.bob.message t).run (P.bob.query H) m σ)
  | 0, t, ρ, σ => ∑ a, ∑ b, if E t a b then
      ((P.alice.key t).run (P.alice.query H) a ρ).trace.re * ((P.bob.key t).run (P.bob.query H) b σ).trace.re else 0

/-- The probability of an event when the protocol is run with the oracle `H`. -/
def prob (H : X → Y) (E : Event M K) : ℝ := P.probFrom H E P.messages [] P.alice.start P.bob.start

/-- The most queries that can be made while `r` messages remain after the transcript `t`. -/
def queriesFrom : ℕ → List M → ℕ
  | r + 1, t =>
    (Finset.univ.sup fun m => queriesFrom r (t ++ [m])) +
      match P.speaker t with
      | .alice => (P.alice.message t).queries
      | .bob => (P.bob.message t).queries
  | 0, t => (P.alice.key t).queries + (P.bob.key t).queries

/-- The total number of queries, on the worst transcript, when each computation is charged for its worst case, however
unlikely. If the transcript determines when each party queries, then this is simply the number of queries. -/
def queries : ℕ := P.queriesFrom P.messages []

/-- No computation of either party makes more than `n` queries. -/
def AtMost (n : ℕ) : Prop := P.alice.AtMost n ∧ P.bob.AtMost n

/-- One of the two parties makes only classical queries. -/
def HasClassicalParty : Prop := P.alice.queriesClassically ∨ P.bob.queriesClassically

end QuantumProtocol
end OneQuantumParty
