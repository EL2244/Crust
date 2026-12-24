import Shared.Cryptography.Definitions.Queries
import Shared.Cryptography.Definitions.Levels
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Two semi-honest parties and a random oracle

This is the model of Section 6 of the paper. Computation is free, so an algorithm is a decision tree (`QueryAlg`), and only
its queries are counted. A `Law` is a probability distribution with finite support.
-/

noncomputable section
namespace SemiHonest
open Cryptography Shared

/-- The strings of `n` bits. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- A task, or functionality, takes the two inputs to a random pair of outputs. It does not mention the oracle. -/
abbrev Task (X Y OA OB : Type) := X → Y → Law (OA × OB)

/-- The deterministic task in which Alice learns `fA x y` and Bob learns `fB x y`. -/
def evaluation {X Y OA OB : Type} (fA : X → Y → OA) (fB : X → Y → OB) : Task X Y OA OB :=
  fun x y => .pure (fA x y, fB x y)

/-! ## Protocols -/

/-- A party with an oracle from `Z` to `V`, messages in `M`, an input in `X` and an output in `O`. Its next message and its
output are computed from its input, its random tape and the messages so far. To recall an earlier answer of the oracle it
asks again, and a repeated query will not be counted. The output is computed after the last message, which comes to the same
as computing it in the party's last round, as the paper does. -/
structure Party (Z V M X O : Type) where
  Tape : Type
  [finiteTape : Finite Tape]
  tape : Law Tape
  say : X → Tape → List M → QueryAlg Z V M
  output : X → Tape → List M → QueryAlg Z V O

/-- Alice and Bob send `messages` messages in turn, starting with Alice. They share a random function from `Point` to the
strings of `width` bits. -/
structure Protocol (X Y OA OB : Type) where
  Point : Type
  [finitePoint : Finite Point]
  width : ℕ
  Message : Type
  [finiteMessage : Finite Message]
  messages : ℕ
  messages_pos : 0 < messages
  alice : Party Point (Word width) Message X OA
  bob : Party Point (Word width) Message Y OB

attribute [instance] Party.finiteTape Protocol.finitePoint Protocol.finiteMessage

namespace Party
variable {Z V M X O : Type} (p : Party Z V M X O)

/-- The queries that a party asks on the way through the transcript `t`, including those for its output. The party sends
the messages whose positions have parity `turn`, which is 0 for Alice and 1 for Bob. -/
def asked (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V) : List Z :=
  ((List.range t.length).flatMap fun i => if i % 2 = turn then (p.say x r (t.take i)).asked H else []) ++
    (p.output x r t).asked H

/-- Everything that a party has seen by the end. -/
structure View where
  input : X
  tape : p.Tape
  transcript : List M
  answers : List (Z × V)

def view (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V) : p.View :=
  ⟨x, r, t, (p.asked turn x r t H).map fun z => (z, H z)⟩

end Party

/-- Each of `μ` and `ν` draws an oracle and a sample. No algorithm that gets the sample and asks the oracle at most `T`
queries tells them apart with advantage above `δ`. -/
def LookAlike {Z V α : Type} (T : ℕ) (δ : ℝ) (μ ν : Law ((Z → V) × α)) : Prop :=
  ∀ D : α → QueryAlg Z V Bool, (∀ a, (D a).AtMost T) →
    |(μ.pr fun w => (D w.2).run w.1 = true) - ν.pr fun w => (D w.2).run w.1 = true| ≤ δ

namespace Protocol
variable {X Y OA OB : Type} (P : Protocol X Y OA OB)

abbrev Oracle := P.Point → Word P.width

/-- The first `i` messages, for the oracle `H`, the inputs `x` and `y`, and the tapes `r` and `s`. -/
def history (H : P.Oracle) (x : X) (r : P.alice.Tape) (y : Y) (s : P.bob.Tape) : ℕ → List P.Message
  | 0 => []
  | i + 1 =>
    let t := history H x r y s i
    t ++ [if i % 2 = 0 then (P.alice.say x r t).run H else (P.bob.say y s t).run H]

/-- The record of one execution. -/
structure Execution where
  oracle : P.Oracle
  transcript : List P.Message
  viewA : P.alice.View
  viewB : P.bob.View
  outputs : OA × OB

/-- Run the protocol on the inputs `x` and `y`, with a uniformly random oracle and independent tapes. -/
def execute (x : X) (y : Y) : Law P.Execution := do
  let H ← unif P.Oracle
  let r ← P.alice.tape
  let s ← P.bob.tape
  let t := P.history H x r y s P.messages
  return { oracle := H, transcript := t, viewA := P.alice.view 0 x r t H, viewB := P.bob.view 1 y s t H
           outputs := ((P.alice.output x r t).run H, (P.bob.output y s t).run H) }

/-- Whatever messages and answers a party receives, it asks at most `k` distinct queries in all. (The list `t` may also
misreport the party's own messages. That asks nothing more of it, since it can ignore them and work them out again.) -/
def QueriesAtMost (k : ℕ) : Prop :=
  ∀ (H : P.Oracle) (t : List P.Message), t.length = P.messages →
    (∀ x r, Nat.card {z // z ∈ P.alice.asked 0 x r t H} ≤ k) ∧ (∀ y s, Nat.card {z // z ∈ P.bob.asked 1 y s t H} ≤ k)

/-- There is no oracle: nobody has a point to query. A distinguisher is then any function of its sample, and `LookAlike`
says that the statistical distance is at most `δ` (see `NoOracleIsStatistical`). -/
def NoOracle : Prop := IsEmpty P.Point

/-- The communication is at most `c` bits: each message is one bit, and there are at most `c` of them. -/
def SendsAtMost (c : ℝ) : Prop := Nat.card P.Message ≤ 2 ∧ P.messages ≤ c

/-! ## Security -/

/-- The simulators make up an oracle and a view from one party's input and output. On every pair of inputs, what they make
looks like the real thing to `T` queries, even together with both outputs. -/
def SimulatedBy (F : Task X Y OA OB) (T : ℕ) (δ : ℝ)
    (simA : X → OA → Law (P.Oracle × P.alice.View)) (simB : Y → OB → Law (P.Oracle × P.bob.View)) : Prop :=
  ∀ x y,
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewA, e.outputs))
      ((F x y).bind fun o => (simA x o.1).map fun w => (w.1, w.2, o)) ∧
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewB, e.outputs))
      ((F x y).bind fun o => (simB y o.2).map fun w => (w.1, w.2, o))

/-- **Definition 6.1.** The protocol securely computes `F` with error `δ` against `T` queries. The simulators may program
the oracle, in the sense that they choose all of it. They do not see the distinguisher's queries (but see
`InteractionDoesNotHelp`). -/
def Secure (F : Task X Y OA OB) (T : ℕ) (δ : ℝ) : Prop := ∃ simA simB, P.SimulatedBy F T δ simA simB

/-- A perfectly private protocol for a function has no oracle and no error. Both parties learn the value. -/
def Perfect {O : Type} (P : Protocol X Y O O) (f : X → Y → O) : Prop := P.NoOracle ∧ P.Secure (evaluation f f) 0 0

/-- A simulator that does not program the oracle: it is handed a uniformly random one, and asks it at most `k` queries. -/
def OnlyQueries {α : Type} (k : ℕ) (sim : Law (P.Oracle × α)) : Prop :=
  ∃ A : Law (QueryAlg P.Point (Word P.width) α), (∀ a ∈ A.support, a.AtMost k) ∧
    sim = (unif P.Oracle).bind fun H => A.map fun a => (H, a.run H)

/-- **Definition 8.1.** On each pair of inputs in `dom`, both outputs are right except with probability `ε`. -/
def Correct (dom : Set (X × Y)) (fA : X → Y → OA) (fB : X → Y → OB) (ε : ℝ) : Prop :=
  ∀ x y, (x, y) ∈ dom → ((P.execute x y).pr fun e => e.outputs ≠ (fA x y, fB x y)) ≤ ε

/-- **Definition 8.1.** With `T` queries, neither party can tell apart two inputs of the other that give it the same
output. -/
def Private (dom : Set (X × Y)) (fA : X → Y → OA) (fB : X → Y → OB) (T : ℕ) (ε : ℝ) : Prop :=
  (∀ x y y', (x, y) ∈ dom → (x, y') ∈ dom → fA x y = fA x y' →
    LookAlike T ε ((P.execute x y).map fun e => (e.oracle, e.viewA)) ((P.execute x y').map fun e => (e.oracle, e.viewA))) ∧
  (∀ x x' y, (x, y) ∈ dom → (x', y) ∈ dom → fB x y = fB x' y →
    LookAlike T ε ((P.execute x y).map fun e => (e.oracle, e.viewB)) ((P.execute x' y).map fun e => (e.oracle, e.viewB)))

end Protocol

/-! ## When a task is possible

A family of tasks is indexed by the security parameter `κ`. -/

variable {X Y OA OB : ℕ → Type}

/-- The number of messages, the number of queries and the length of the oracle's answers are polynomial. As in the paper,
the length of a message is not limited. -/
def PolynomialCost (P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) : Prop :=
  PolyBounded (fun κ => (P κ).messages) ∧ PolyBounded (fun κ => (P κ).width) ∧
    ∃ k, PolyBounded k ∧ ∀ κ, (P κ).QueriesAtMost (k κ)

/-- The protocols have polynomial cost, and against any polynomial number `T` of queries their error is negligible. The
simulators may depend on `T`. -/
def Performs (P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)) : Prop :=
  PolynomialCost P ∧ ∀ T, PolyBounded T → ∃ δ, Negligible δ ∧ ∀ κ, (P κ).Secure (F κ) (T κ) (δ κ)

/-- The hypothesis of Corollary 8.3: the protocols have polynomial cost, and their errors in the sense of Definition 8.1 are
negligible. -/
structure ComputesPrivately (P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (dom : ∀ κ, Set (X κ × Y κ))
    (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ) : Prop where
  cost : PolynomialCost P
  correct : ∃ ε, Negligible ε ∧ ∀ κ, (P κ).Correct (dom κ) (fA κ) (fB κ) (ε κ)
  privacy : ∀ T, PolyBounded T → ∃ ε, Negligible ε ∧ ∀ κ, (P κ).Private (dom κ) (fA κ) (fB κ) (T κ) (ε κ)

/-- The task can be performed in the random oracle model. -/
def PossibleWithOracle (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)) : Prop := ∃ P, Performs P F

/-- There are statistically secure protocols with no oracle and polynomially many messages. -/
def PossibleWithoutOracle (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)) : Prop :=
  ∃ (P : ∀ κ, Protocol (X κ) (Y κ) (OA κ) (OB κ)) (δ : ℕ → ℝ), PolyBounded (fun κ => (P κ).messages) ∧ Negligible δ ∧
    ∀ κ, (P κ).NoOracle ∧ (P κ).Secure (F κ) 0 (δ κ)

/-- Short inputs take polynomially many values. -/
def Short (X : ℕ → Type) : Prop := (∀ κ, Finite (X κ) ∧ Nonempty (X κ)) ∧ PolyBounded fun κ => Nat.card (X κ)

/-- Long inputs can be written with polynomially many bits. Short inputs are a special case. -/
def Long (X : ℕ → Type) : Prop := (∀ κ, Finite (X κ) ∧ Nonempty (X κ)) ∧ PolyBounded fun κ => Nat.log 2 (Nat.card (X κ))

/-! ## The vote (Section 7) -/

namespace Vote

abbrev Document (κ : ℕ) := Word (4 * κ)

abbrev Key (κ : ℕ) := Word (2 * κ)

/-- Alice has a document, and either supplies a key or leaves it to the task to draw one. -/
abbrev Proposal (κ : ℕ) := Document κ × Option (Key κ)

/-- Bob either votes outright, or names a key and a position. -/
abbrev Ballot (κ : ℕ) := Bool ⊕ Key κ × Fin (4 * κ)

/-- Both parties learn either nothing, or the vote, the document and the key. -/
abbrev Outcome (κ : ℕ) := Option (Bool × Document κ × Key κ)

variable {κ : ℕ}

/-- The right key votes with the bit of the document at the named position. A wrong key counts as a no. -/
def tally (m : Document κ) (z : Key κ) : Ballot κ → Bool
  | .inl v => v
  | .inr (z', i) => if z' = z then m i else false

/-- Everything is revealed, unless the key was drawn and the vote is no. -/
def outcome (x : Proposal κ) (z : Key κ) (v : Bool) : Outcome κ := if x.2 = none ∧ v = false then none else some (v, x.1, z)

end Vote

open Vote in
/-- The task draws a key if Alice supplied none, and tells both parties the outcome. -/
def vote (κ : ℕ) : Task (Proposal κ) (Ballot κ) (Outcome κ) (Outcome κ) := fun x ballot => do
  let z ← x.2.elim (unif (Key κ)) .pure
  let o := outcome x z (tally x.1 z ballot)
  return (o, o)

/-! ## Tables (Sections 3.1 and 8.9)

In the table of a function, Alice's input picks the row and Bob's picks the column. Two cells are *adjacent* if they share a row or
a column and hold the same value. A cut is *safe* if it separates no adjacent cells. -/

/-- Safe cuts divide the rectangle with the rows `I` and the columns `J` into pieces that each hold a single value. -/
inductive DecomposableOn {X Y O : Type} (f : X → Y → O) : Set X → Set Y → Prop
  | constant {I J} (o : O) : (∀ x ∈ I, ∀ y ∈ J, f x y = o) → DecomposableOn f I J
  | rows {I I' J} : (∀ x ∈ I, ∀ x' ∈ I', ∀ y ∈ J, f x y ≠ f x' y) →
    DecomposableOn f I J → DecomposableOn f I' J → DecomposableOn f (I ∪ I') J
  | columns {I J J'} : (∀ y ∈ J, ∀ y' ∈ J', ∀ x ∈ I, f x y ≠ f x y') →
    DecomposableOn f I J → DecomposableOn f I J' → DecomposableOn f I (J ∪ J')

/-- The whole table can be cut up in this way. -/
def Decomposable {X Y O : Type} (f : X → Y → O) : Prop := DecomposableOn f .univ .univ

/-- **The auction** (Example 8.19). The job goes to the lower bidder, or to Alice if the bids are equal. The parity of the
result names the winner, and half of it is the winner's price. -/
def auction {N : ℕ} (x y : Fin N) : ℕ := min (2 * x.val) (2 * y.val + 1)

/-- **The cycle** (Example 8.18). The result shows both inputs, except that it hides `x` if `y - x` is 0 or 1 modulo `N`, and hides
`y` if `y - x` is `N / 2` or `N / 2 + 1`. -/
def cycle {N : ℕ} (x y : Fin N) : Option (Fin N) × Option (Fin N) :=
  let d := (y - x).val
  if d = 0 ∨ d = 1 then (none, some y) else if d = N / 2 ∨ d = N / 2 + 1 then (some x, none) else (some x, some y)

end SemiHonest
