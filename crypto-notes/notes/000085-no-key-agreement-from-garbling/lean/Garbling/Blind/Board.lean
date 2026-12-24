import Garbling.Blind.Entries

/-!
# States and views (Appendix A.2.1)

In the ideal execution the parties share no oracle. Each answers its own queries and keeps them in a private list, and
some answers are made public on a *board*.

The paper's state is a record of all announcements, from which Eve computes the laws `α` and `β` of the two views. Ours
is the board together with these two laws, so the views are independent given the state by definition. There are two
smaller differences. We keep the weights of the two parties separate and do not average them, and a query stays in the
set of deferred queries after it has been published.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

/-- The view of a party. -/
structure View (σ : Setting) where
  /-- All that the protocol remembers: the party's coins and the answers to its direct queries. -/
  mem : σ.C.Mem
  /-- False once the view has been aborted. -/
  alive : Prop
  /-- The private list: the entries that the party has drawn, and the outputs of its programming runs. -/
  list : Entries
  /-- The deferred queries that the party expects the remaining rounds to make. -/
  reserved : Finset Query

/-- All that is public. -/
structure Board (σ : Setting) where
  /-- The messages so far. -/
  msgs : List σ.C.Msg
  /-- The published queries with their answers. An answer that came from a decoy may be false. -/
  pub : Entries
  /-- The earliest published circuit that a garbled pair matches. -/
  circuit : GarbledPair → Option LabeledCircuit
  /-- The programmed evaluations, which are answered like hashes. -/
  prog : Finset GarbledPair
  /-- The evaluations that decoys have made too heavy to learn, and that Eve ignores for the time being. -/
  deferred : Finset Query

/-- What Eve keeps: the board, and the law of each party's view. -/
structure State (σ : Setting) where
  board : Board σ
  law : Party → Law (View σ)

variable {σ : Setting}

/-- An aborted view marks a failure. It holds nothing. -/
def View.abort (w : View σ) : View σ := ⟨w.mem, False, ∅, ∅⟩

/-- Abort the view if it has the property `bad`. -/
def View.abortIf (bad : View σ → Prop) (w : View σ) : View σ := if bad w then w.abort else w

namespace Board
variable (B : Board σ) (w : View σ)

/-- The query is answered without running a circuit. -/
def Plain (q : Query) : Prop := ∀ e, q = .eval e → e ∈ B.prog

/-- Anyone can answer the query (Definition A.3). -/
def Public (q : Query) : Prop := q ∈ B.pub ∨ ∃ e, q = .eval e ∧ e ∉ B.prog ∧ B.circuit e ≠ none

/-- `z` is a private circuit of the view, and `e` matches it. -/
def Owns (z : LabeledCircuit) (e : GarbledPair) : Prop :=
  .garble z ∉ B.pub ∧ ∃ r, w.list.lookup (.garble z) = some r ∧ e.Matches z r

/-- The view holds the query (Definition A.3): it is not public, and the view has listed it, can answer it by running a
private circuit, or has reserved it. -/
def Holds (q : Query) : Prop :=
  ¬B.Public q ∧ (q ∈ w.list ∨ (∃ e z, q = .eval e ∧ e ∉ B.prog ∧ B.Owns w z e) ∨ q ∈ w.reserved)

/-- Programming `W` would make the view run one of its circuits for a second time. -/
def RunsTwice (W : Finset GarbledPair) : Prop :=
  ∃ z, ∃ e ∈ W, ∃ e' ∈ W ∪ B.prog, e ≠ e' ∧ B.Owns w z e ∧ B.Owns w z e'

/-- The query is the garbling of a private circuit that has not had its one programming run. -/
def Unspent (q : Query) : Prop := ∃ z, q = .garble z ∧ q ∉ B.pub ∧ ∀ e ∈ B.prog, ¬B.Owns w z e

/-- The total length of the private list, with room for the programming runs and the rounds that are still to come. No
rule increases it, and this is our form of the count in Lemma A.7(b). -/
def size : ℕ := ∑ q ∈ w.list.keys, (if B.Unspent w q then 3 else 1) * q.length + 3 * σ.C.budget w.mem

/-- The view is one that the rules can produce. -/
structure Allows : Prop where
  dead : ¬w.alive → w.list = ∅ ∧ w.reserved = ∅
  short : ∀ q r, w.list.lookup q = some r → q.length ≤ σ.n ∧ r.Short σ.n
  /-- The garblings of small shape are published at the start, so nobody ever draws one. -/
  large : ∀ z, .garble z ∈ w.list → z.shape.Large σ.x
  size_le : B.size w ≤ 3 * σ.n
  reserved_subset : w.reserved ⊆ B.deferred

/-- The board is one that the rules can produce. -/
structure Proper : Prop where
  /-- The circuit chosen for a garbled pair is published, and the pair matches it. -/
  circuit_some : ∀ e z, B.circuit e = some z → ∃ r, B.pub.lookup (.garble z) = some r ∧ e.Matches z r
  /-- If none is chosen, then the pair matches no published circuit. -/
  circuit_none : ∀ e z r, B.circuit e = none → B.pub.lookup (.garble z) = some r → ¬e.Matches z r
  small : ∀ z : LabeledCircuit, ¬z.shape.Large σ.x → .garble z ∈ B.pub
  /-- An evaluation has to be programmed before it can be published. -/
  plain : ∀ q ∈ B.pub, B.Plain q
  prog_short : ∀ e ∈ B.prog, (Query.eval e).length ≤ σ.n
  deferred_eval : ∀ q ∈ B.deferred, ¬q.IsPlain ∧ q.length ≤ σ.n

/-- Every deferred query is programmed or public. This fails only in the middle of a programming step. -/
def Settled : Prop := ∀ q ∈ B.deferred, B.Plain q ∨ B.Public q

/-- Add entries to the public list. Earlier entries, and earlier choices of circuits, are kept. -/
def publish (new : Entries) : Board σ :=
  { B with
    pub := B.pub ∪ new
    circuit := fun e =>
      (B.circuit e).or (first fun z => ∃ r, (B.pub ∪ new).lookup (.garble z) = some r ∧ e.Matches z r) }

end Board

namespace State
variable (S : State σ)

/-- The joint law `α × β` of the two views. -/
def views : Law (Party → View σ) := Law.pi S.law

/-- The probability that a party holds a query (Definition A.4, for one party at a time). -/
def weight (p : Party) (q : Query) : ℝ := (S.law p).pr (S.board.Holds · q)

/-- The party holds each query that is not deferred with probability at most `ε`. -/
def Light (p : Party) (ε : ℝ) : Prop := ∀ q ∉ S.board.deferred, S.weight p q ≤ ε

/-- The state is one that the rules can produce. -/
structure Proper : Prop where
  board : S.board.Proper
  views : ∀ p, ∀ w ∈ (S.law p).support, S.board.Allows w

/-- Abort the views with the property `bad`. -/
def abortIf (bad : Party → View σ → Prop) : State σ := ⟨S.board, fun p => (S.law p).map (View.abortIf (bad p))⟩

end State

end Garbling.Blind
