import Garbling.Definitions.Basic
import Shared.Probability.Measure.Definitions

/-!
# Ideal garbling (Section 5.1)

The oracle hashes, garbles and evaluates. It also shows a circuit to an eavesdropper who has the labels of two different
inputs. All its randomness is in a table with one independent entry for each query.
-/

noncomputable section
namespace Garbling
open Cryptography MeasureTheory Classical

/-- Some element with the property `P`, if there is one. The paper takes the first in lexicographic order; here the
choice is fixed but arbitrary. It matters only when two circuits happen to have the same garbling. -/
def first {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none

/-! ## Queries and answers -/

/-- The combined length of a description and its labels. -/
def Shape.u (τ : Shape) : ℕ := τ.size + 2 * (τ.inputs * τ.κ)

/-- The description of a circuit, with two distinct labels for each input bit. -/
structure LabeledCircuit where
  shape : Shape
  code : Word shape.size
  label : Fin shape.inputs → Bool → Word shape.κ
  distinct : ∀ i, label i false ≠ label i true

/-- A garbled circuit and a garbled input. -/
structure GarbledPair where
  shape : Shape
  circuit : Word (4 * shape.u)
  input : Fin shape.inputs → Word shape.κ

/-- The queries of the parties, and of circuits. -/
inductive Query
  | hash (v : List Bool)
  | garble (z : LabeledCircuit)
  | eval (e : GarbledPair)

/-- The eavesdropper has one more kind of query. -/
inductive EveQuery
  | ask (q : Query)
  | reveal (e e' : GarbledPair)

inductive Answer
  | bits (v : List Bool)
  | circuit (z : LabeledCircuit)
  | error

/-- A string of fixed length as an answer. -/
def Answer.word {n : ℕ} (w : Word n) : Answer := .bits (List.ofFn w)

/-- The length of a query. That of a garbling or an evaluation is the length of the garbled circuit, which is at least
four times that of the circuit. The cost of an algorithm is the total length of its queries. -/
def Query.length : Query → ℕ
  | hash v => max 4 v.length
  | garble z => 4 * z.shape.u
  | eval e => 4 * e.shape.u

def EveQuery.length : EveQuery → ℕ
  | ask q => q.length
  | reveal e e' => (Query.eval e).length + (Query.eval e').length

/-! ## Circuits -/

/-- A circuit format (Definition 5.1) says which algorithm each description stands for. The algorithm may hash, garble
and evaluate, at a cost of at most the length of its description. Its computation is not restricted. -/
structure Format where
  circuit (τ : Shape) (code : Word τ.size) (x : Word τ.inputs) : QueryAlg Query Answer (Word τ.outputs)
  cost : ∀ τ code x, (circuit τ code x).CostsAtMost Query.length τ.size

/-- No circuit of the format ever evaluates another. -/
def Format.EvaluationFree (F : Format) : Prop := ∀ τ code x O e, .eval e ∉ (F.circuit τ code x).asked O

/-- The garbled circuit `G` together with the labels of the input `x`. -/
def LabeledCircuit.encode (z : LabeledCircuit) (G : Word (4 * z.shape.u)) (x : Word z.shape.inputs) : GarbledPair :=
  ⟨z.shape, G, fun i => z.label i (x i)⟩

/-- The input whose labels are in `e`. There is at most one, because the two labels of a bit differ, and the oracle asks
for it only when there is one. -/
def LabeledCircuit.decode (z : LabeledCircuit) (e : GarbledPair) : Word z.shape.inputs :=
  epsilon fun x => ∃ G, e = z.encode G x

/-- The run of the circuit `z` on the input whose labels are in `e`. -/
def Format.start (F : Format) (z : LabeledCircuit) (e : GarbledPair) : QueryAlg Query Answer (Word z.shape.outputs) :=
  F.circuit z.shape z.code (z.decode e)

/-! ## The oracle (Definition 5.2) -/

abbrev Table : Type := Query → Answer

/-- `e` consists of the garbled circuit `r` and of the labels that `z` gives to some input. -/
def GarbledPair.Matches (e : GarbledPair) (z : LabeledCircuit) (r : Answer) : Prop :=
  ∃ G x, r = .word G ∧ e = z.encode G x

/-- `e` matches `z` and the garbling of `z` in the table. -/
def GarbledPair.ValidFor (e : GarbledPair) (H : Table) (z : LabeledCircuit) : Prop := e.Matches z (H (.garble z))

/-- The oracle answers a valid evaluation by running the circuit, and every other query from the table. The queries of
the run are always shorter than the evaluation, so the test on their length only shows that the recursion ends (see
`oracle_eval`). -/
def oracle (F : Format) (H : Table) (q : Query) : Answer :=
  let inner q' := if q'.length < q.length then oracle F H q' else .error
  match q with
  | .eval e => (first (e.ValidFor H)).elim (H q) fun z => .word ((F.start z e).run inner)
  | _ => H q
termination_by q.length

/-- Two different garbled pairs that are valid for the same circuit reveal it. -/
def eveOracle (F : Format) (H : Table) : EveQuery → Answer
  | .ask q => oracle F H q
  | .reveal e e' => (first fun z => e ≠ e' ∧ e.ValidFor H z ∧ e'.ValidFor H z).elim .error .circuit

/-! ## The random table -/

/-- The two oracles differ in their answer to an invalid evaluation: an error, or a random string. -/
inductive Mode
  | rejecting
  | blind

/-- The law of one entry of the table. -/
def entry : Mode → Query → Law Answer
  | _, .hash v => law (Answer.word (n := v.length))
  | _, .garble z => law (Answer.word (n := 4 * z.shape.u))
  | .rejecting, .eval _ => .pure .error
  | .blind, .eval e => law (Answer.word (n := e.shape.outputs))

/-- Every set of answers is an event. -/
instance : MeasurableSpace Answer := ⊤

/-- The random table has an independent entry for each of the infinitely many queries (see
`Sanity.entries_independent`). -/
def randomTable (mode : Mode) : Measure Table := .infinitePi fun q => (entry mode q).toMeasure

end Garbling
