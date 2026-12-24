import Garbling.Blind.Holding

/-!
# Answering queries, and the continuation (Definitions A.1 and A.5)

A *world* answers every query. It is a table, together with the circuit, if any, that each evaluation runs. Circuits do
not evaluate, so the table alone answers their queries. The world of a board runs no circuit for a programmed
evaluation, and prefers public circuits to others.

A party does not know the whole table, so it can choose only among the circuits whose garblings it has seen. A *session*
runs an algorithm in this way, as Definition A.1 prescribes. It differs from the run in the world only if a garbled
circuit is guessed. A world has no state and is easier to reason about, so we use sessions only where it matters which
entries have been read.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

/-- An oracle for circuits that do not evaluate. -/
structure World where
  table : Table
  /-- The circuit that an evaluation runs. If there is none, it is answered from the table. -/
  select : GarbledPair → Option LabeledCircuit

namespace World
variable {α : Type} (F : Format) (W : World)

/-- The answer of the world to a query. -/
def answer : Query → Answer
  | .eval e => (W.select e).elim (W.table (.eval e)) fun z => .word ((F.start z e).run W.table)
  | q => W.table q

/-- The hidden queries of a query. -/
def hidden : Query → Finset Query
  | .eval e => (W.select e).elim ∅ fun z => ((F.start z e).asked W.table).toFinset
  | _ => ∅

/-- A query with its hidden queries. -/
def touches (q : Query) : Finset Query := insert q (W.hidden F q)

/-- The direct and hidden queries of an algorithm. -/
def touched (A : QueryAlg Query Answer α) : Finset Query := (A.asked (W.answer F)).toFinset.biUnion (W.touches F)

/-- The two worlds treat the query in the same way, apart from the answers to its hidden queries. -/
structure AgreesAt (W W' : World) (q : Query) : Prop where
  select : ∀ e, q = .eval e → W'.select e = W.select e
  table : (∀ e, q = .eval e → W.select e = none) → W'.table q = W.table q

end World

namespace Board
variable {α : Type} {σ : Setting} (B : Board σ)

/-- The world of someone who knows only some of the garblings in the table `T`. An evaluation that is not programmed
runs the earliest public circuit that it matches, or else the first known one. -/
def worldKnowing (T : Table) (known : Query → Prop) : World :=
  ⟨T, fun e => if e ∈ B.prog then none else (B.circuit e).or (first fun z => known (.garble z) ∧ e.ValidFor T z)⟩

/-- The world of the board, if the unpublished entries are those of `T`. -/
def world (T : Table) : World := B.worldKnowing (B.pub.overlay T) fun _ => True

/-- The output of an algorithm and its direct and hidden queries, if it starts out knowing the entries `D` of `T` and
comes to know each entry that it touches. -/
def session (T : Table) : QueryAlg Query Answer α → Finset Query → α × Finset Query
  | .ret a, _ => (a, ∅)
  | .ask q k, D =>
    let W := B.worldKnowing (B.pub.overlay T) (· ∈ D)
    let later := session T (k (W.answer σ.F q)) (D ∪ W.touches σ.F q)
    (later.1, W.touches σ.F q ∪ later.2)

/-- The remaining rounds of the conversation. -/
def rest (v : Party → View σ) : QueryAlg Query Answer σ.C.Outcome :=
  σ.C.rest (σ.n - B.msgs.length) B.msgs fun p => (v p).mem

end Board

variable {σ : Setting}

/-- Both private lists together, with priority to Alice's. -/
def lists (v : Party → View σ) : Entries := (v .alice).list ∪ (v .bob).list

/-- The two views could belong to one execution: neither is aborted, they agree on their common entries, and no garbled
pair matches two of their circuits. -/
structure Board.Compatible (B : Board σ) (v : Party → View σ) : Prop where
  alive : ∀ p, (v p).alive
  agree : ∀ p p' q r r', B.Plain q → (v p).list.lookup q = some r → (v p').list.lookup q = some r' → r = r'
  unique : ∀ p p' z z' r r' (e : GarbledPair), (v p).list.lookup (.garble z) = some r →
    (v p').list.lookup (.garble z') = some r' → e.Matches z r → e.Matches z' r' → z = z'

/-- The set `Q(S, a, b)` of Definition A.5: the direct and hidden queries of the remaining rounds, if the entries that
nobody has drawn yet are those of `H`. The paper makes it empty if a view is aborted, and we do so for all incompatible
views. -/
def Board.future (B : Board σ) (v : Party → View σ) (H : Table) : Finset Query :=
  if B.Compatible v then (B.world ((lists v).overlay H)).touched σ.F (B.rest v) else ∅

end Garbling.Blind
