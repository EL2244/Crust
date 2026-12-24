import Shared.Cryptography.Definitions.Transcripts
import SemiHonest.Definitions

/-!
# A test of the model: parties with memory

The parties of the paper remember the oracle's answers, and pay for every query. Those of `SemiHonest.Definitions` ask again, and
pay only for distinct queries. This file writes down the first kind, and states that the second kind can do whatever the first can.
No other statement uses it.
-/

noncomputable section
namespace SemiHonest
open Cryptography

namespace Memory

/-- What a party remembers: the messages so far, and its queries with their answers. -/
structure Record (Z V M : Type) where
  messages : List M
  answers : List (Z × V)

/-- A party computes its next message and its output from its input, its random tape and its record. -/
structure Party (Z V M X O : Type) where
  Tape : Type
  [finiteTape : Finite Tape]
  tape : Law Tape
  say : X → Tape → Record Z V M → QueryAlg Z V M
  output : X → Tape → Record Z V M → QueryAlg Z V O

namespace Party
variable {Z V M X O : Type} (p : Party Z V M X O) (turn : ℕ) (x : X) (r : p.Tape) (t : List M) (H : Z → V)

/-- The party's record after as many rounds as `t` has messages. In the rounds of parity `turn` it asks its queries and sends a
message of its own. In the others it receives the message from `t`. -/
def record : Record Z V M :=
  t.foldl (init := ⟨[], []⟩) fun u m =>
    if u.messages.length % 2 = turn then ⟨u.messages ++ [(p.say x r u).run H], u.answers ++ (p.say x r u).trace H⟩
    else ⟨u.messages ++ [m], u.answers⟩

/-- All its queries with their answers, including those for its output. A query that is asked twice is listed twice. -/
def answers : List (Z × V) := (p.record turn x r t H).answers ++ (p.output x r (p.record turn x r t H)).trace H

/-- The input, the tape, the transcript, and the queries with their answers. -/
abbrev View := X × p.Tape × List M × List (Z × V)

end Party

/-! The remaining definitions follow their namesakes in `SemiHonest.Definitions`. -/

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

namespace Protocol
variable {X Y OA OB : Type} (P : Protocol X Y OA OB)

abbrev Oracle := P.Point → Word P.width

def history (H : P.Oracle) (x : X) (r : P.alice.Tape) (y : Y) (s : P.bob.Tape) : ℕ → List P.Message
  | 0 => []
  | i + 1 =>
    let t := history H x r y s i
    t ++ [if i % 2 = 0 then (P.alice.say x r (P.alice.record 0 x r t H)).run H else (P.bob.say y s (P.bob.record 1 y s t H)).run H]

structure Execution where
  oracle : P.Oracle
  transcript : List P.Message
  viewA : P.alice.View
  viewB : P.bob.View
  outputs : OA × OB

def execute (x : X) (y : Y) : Law P.Execution := do
  let H ← unif P.Oracle
  let r ← P.alice.tape
  let s ← P.bob.tape
  let t := P.history H x r y s P.messages
  return { oracle := H, transcript := t, viewA := (x, r, t, P.alice.answers 0 x r t H), viewB := (y, s, t, P.bob.answers 1 y s t H)
           outputs := ((P.alice.output x r (P.alice.record 0 x r t H)).run H, (P.bob.output y s (P.bob.record 1 y s t H)).run H) }

/-- Whatever messages and answers a party receives, it asks at most `k` queries in all. -/
def QueriesAtMost (k : ℕ) : Prop :=
  ∀ (H : P.Oracle) (t : List P.Message), t.length = P.messages →
    (∀ x r, (P.alice.answers 0 x r t H).length ≤ k) ∧ (∀ y s, (P.bob.answers 1 y s t H).length ≤ k)

def Secure (F : Task X Y OA OB) (T : ℕ) (δ : ℝ) : Prop :=
  ∃ (simA : X → OA → Law (P.Oracle × P.alice.View)) (simB : Y → OB → Law (P.Oracle × P.bob.View)), ∀ x y,
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewA, e.outputs))
      ((F x y).bind fun o => (simA x o.1).map fun w => (w.1, w.2, o)) ∧
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewB, e.outputs))
      ((F x y).bind fun o => (simB y o.2).map fun w => (w.1, w.2, o))

end Protocol
end Memory

/-- The parties of a protocol with memory can be replaced by parties without, who pay for no more queries and are exactly as secure.
The executions stay the same except for the views, and each party can work out either of its two views from the other. So the
theorems that remove the oracle also hold for parties with memory. -/
def MemoryDoesNotHelp : Prop :=
  ∀ (X Y OA OB : Type) (P : Memory.Protocol X Y OA OB), ∃ alice bob,
    let Q : Protocol X Y OA OB := { P with alice, bob }
    (∀ k, P.QueriesAtMost k → Q.QueriesAtMost k) ∧ (∀ F T δ, P.Secure F T δ ↔ Q.Secure F T δ) ∧
    (∃ (a : P.alice.View → Q.alice.View) (b : P.bob.View → Q.bob.View), ∀ x y,
      Q.execute x y = (P.execute x y).map fun e => { e with viewA := a e.viewA, viewB := b e.viewB }) ∧
    ∃ (a : Q.alice.View → P.alice.View) (b : Q.bob.View → P.bob.View), ∀ x y,
      P.execute x y = (Q.execute x y).map fun e => { e with viewA := a e.viewA, viewB := b e.viewB }

end SemiHonest
