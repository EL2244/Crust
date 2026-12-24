import Mathlib
import Shared.Cryptography.Definitions.Queries
import Shared.Quantum.Definitions.Queries

/-!
# Definitions

Orientations of the cube, the two search problems of the paper, and the algorithms that may try to solve them.

From the shared library we use `Law α`, a probability distribution with finite support (`pr` is a probability and `ex` an
expectation), `QueryAlg`, a decision tree, and `QueryAlgorithm`, a quantum query algorithm.
-/

noncomputable section
namespace UniqueSink
open Cryptography Shared.Quantum Matrix
open scoped Kronecker

variable {n : ℕ}

/-! ## Unique sink orientations -/

/-- A vertex of the `n`-dimensional cube. -/
abbrev Vertex (n : ℕ) := Fin n → Bool

/-- The other end of the edge at `v` in direction `i`. -/
def neighbor (v : Vertex n) (i : Fin n) : Vertex n := Function.update v i (!v i)

/-- The face through `w` in which the coordinates in `free` vary. -/
def face (free : Finset (Fin n)) (w : Vertex n) : Set (Vertex n) := {v | ∀ i ∉ free, v i = w i}

/-- An outmap gives each vertex the set of directions of its outgoing edges. -/
abbrev Outmap (n : ℕ) := Vertex n → Finset (Fin n)

/-- There is an edge directed from `v` to `u`. -/
def Edge (s : Outmap n) (v u : Vertex n) : Prop := ∃ i ∈ s v, u = neighbor v i

/-- Every edge has exactly one direction, and every face has exactly one sink. -/
structure IsUniqueSinkOrientation (s : Outmap n) : Prop where
  one_direction : ∀ v i, i ∈ s v ↔ i ∉ s (neighbor v i)
  unique_sink : ∀ free w, ∃! v, v ∈ face free w ∧ ∀ u ∈ face free w, ¬Edge s v u

/-- There is no directed cycle. -/
def IsAcyclic (s : Outmap n) : Prop := ∀ v, ¬Relation.TransGen (Edge s) v v

/-- The orientation that directs each edge toward the smaller value of `f`. -/
def descent (f : Vertex n → ℕ) : Outmap n := fun v => {i | f (neighbor v i) < f v}

/-- An injective function whose descent is a unique sink orientation, so that it has one local minimum on every face. -/
def IsCompletelyUnimodal (f : Vertex n → ℕ) : Prop := f.Injective ∧ IsUniqueSinkOrientation (descent f)

/-- One step of the Bottom-Antipodal rule: jump to the target of `v`, by flipping every coordinate whose edge is outgoing. -/
def jump (s : Outmap n) (v : Vertex n) : Vertex n := fun i => if i ∈ s v then !v i else v i

/-! ## The two problems -/

/-- A search problem on the cube. The input is hidden. A query names a vertex and is answered by a string of bits, and
the task is to name a vertex that is a solution. -/
structure Problem (n : ℕ) : Type 1 where
  Input : Type
  answerLength : ℕ
  answer : Input → Vertex n → Fin answerLength → ZMod 2
  IsSolution : Input → Vertex n → Prop

/-- A number below `2 ^ k`, written in binary. -/
def binary (k x : ℕ) : Fin k → ZMod 2 := fun i => if x.testBit i then 1 else 0

/-- Find the sink of an acyclic unique sink orientation. A query returns the outmap of a vertex, as its indicator vector. -/
def findSink (n : ℕ) : Problem n where
  Input := {s : Outmap n // IsUniqueSinkOrientation s ∧ IsAcyclic s}
  answerLength := n
  answer s v := Set.indicator (s.1 v) 1
  IsSolution s v := s.1 v = ∅

/-- Minimize a completely unimodal function with values below `4 ^ n`. A query returns the value, in `2 * n` bits, and
the outmap. -/
def findMinimum (n : ℕ) : Problem n where
  Input := {f : Vertex n → ℕ // IsCompletelyUnimodal f ∧ ∀ v, f v < 4 ^ n}
  answerLength := 2 * n + n
  answer f v := Fin.append (binary (2 * n) (f.1 v)) (Set.indicator (descent f.1 v) 1)
  IsSolution f v := ∀ u, f.1 v ≤ f.1 u

/-- The answers to queries. Their addition is XOR. -/
abbrev Problem.Answer (p : Problem n) := Fin p.answerLength → ZMod 2

/-- The quantum oracle |v, w⟩ ↦ |v, w ⊕ answer v⟩ of the input `x`. -/
def Problem.oracle (p : Problem n) (x : p.Input) : Op (Vertex n × p.Answer) := standardOracle (p.answer x)

variable {p : Problem n}

/-! ## Algorithms that make one query at a time

In each model, here and below, `A.success μ` is the probability that `A` returns a solution when the input is drawn from `μ`.
For one fixed input `x` it is `A.success (.pure x)`. -/

/-- A randomized algorithm is a random decision tree. Finite support loses nothing, since only finitely many trees never
repeat a query. -/
abbrev Randomized (p : Problem n) := Law (QueryAlg (Vertex n) p.Answer (Vertex n))

def Randomized.success (A : Randomized p) (μ : Law p.Input) : ℝ :=
  μ.ex fun x => A.pr fun tree => p.IsSolution x (tree.run (p.answer x))

/-- The algorithm makes at most `Q` queries, on every input and whatever its random choices. -/
def Randomized.AtMost (A : Randomized p) (Q : ℕ) : Prop :=
  ∀ x, ∀ tree ∈ A.support, (tree.asked (p.answer x)).length ≤ Q

/-- The expected number of queries when the input is drawn from `μ`. -/
def Randomized.expectedQueries (A : Randomized p) (μ : Law p.Input) : ℝ :=
  μ.ex fun x => A.ex fun tree => (tree.asked (p.answer x)).length

/-- A quantum algorithm. It makes `A.queries` queries. -/
abbrev Quantum (p : Problem n) := QueryAlgorithm (Vertex n × p.Answer) (Vertex n)

def Quantum.success (A : Quantum p) (μ : Law p.Input) : ℝ :=
  μ.ex fun x => A.prob (p.oracle x) (p.IsSolution x)

/-! ## Algorithms that make their queries in rounds -/

/-- In each round the algorithm names a list of vertices, of any length, and receives the list of their answers. -/
abbrev RandomizedInRounds (p : Problem n) := Law (QueryAlg (List (Vertex n)) (List p.Answer) (Vertex n))

def RandomizedInRounds.success (A : RandomizedInRounds p) (μ : Law p.Input) : ℝ :=
  μ.ex fun x => A.pr fun tree => p.IsSolution x (tree.run (List.map (p.answer x)))

/-- The algorithm makes at most `Q` queries in at most `R` rounds, on every input and whatever its random choices. -/
def RandomizedInRounds.AtMost (A : RandomizedInRounds p) (Q R : ℕ) : Prop :=
  ∀ x, ∀ tree ∈ A.support,
    (tree.asked (List.map (p.answer x))).flatten.length ≤ Q ∧ (tree.asked (List.map (p.answer x))).length ≤ R

/-- A quantum algorithm with `width` query registers and a workspace. In round `t` the oracle is applied to each of the
registers in `active t`, and then the unitary `step t` is applied to everything. At the end everything is measured, and
`output` of the outcome is returned. As in the paper, the rounds may differ in size, and their sizes are fixed in advance. -/
structure QuantumInRounds (p : Problem n) : Type 1 where
  width : ℕ
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  rounds : ℕ
  active : ℕ → Finset (Fin width)
  start : Ket ((Fin width → Vertex n × p.Answer) × Work)
  start_isState : IsState start
  step : ℕ → Op ((Fin width → Vertex n × p.Answer) × Work)
  step_isUnitary : ∀ t, IsUnitary (step t)
  output : (Fin width → Vertex n × p.Answer) × Work → Vertex n

namespace QuantumInRounds
attribute [instance] fintype decidableEq

/-- The number of queries in all rounds together. -/
def queries (A : QuantumInRounds p) : ℕ := ∑ t ∈ Finset.range A.rounds, (A.active t).card

/-- The state at the end, on the input `x`. -/
def finalState (A : QuantumInRounds p) (x : p.Input) : Ket ((Fin A.width → Vertex n × p.Answer) × A.Work) :=
  evolve (fun t => A.step t * (tensorPi fun j => if j ∈ A.active t then p.oracle x else 1) ⊗ₖ (1 : Op A.Work)) A.rounds
    *ᵥ A.start

def success (A : QuantumInRounds p) (μ : Law p.Input) : ℝ :=
  μ.ex fun x => outcomeProb (A.finalState x) fun z => p.IsSolution x (A.output z)

end QuantumInRounds

end UniqueSink
