import Shared.Quantum.Definitions.Mixed

/-! # Quantum query algorithms

An oracle is a unitary on a query register `Q`. An algorithm alternates between the oracle and unitaries of its own, which
do not depend on the oracle. Only the queries are counted, and their number is fixed in advance. The workspace is any
finite register, so it can hold the algorithm's coins and the outcomes of its measurements, which are deferred to the end. -/

noncomputable section
namespace Shared.Quantum
open Matrix
open scoped Kronecker

/-! ## Oracles -/

section Oracles
variable {X Y Q : Type} [DecidableEq X] [DecidableEq Y]

/-- The standard oracle |x, y⟩ ↦ |x, y + H x⟩. On bit strings, `Y = Fin n → ZMod 2`, addition is XOR.
Access to several functions is access to one function on the disjoint union of their domains. -/
def standardOracle [AddCommGroup Y] (H : X → Y) : Op (X × Y) := basisMap fun p => (p.1, p.2 + H p.1)

/-- A permutation and its inverse as one function: the first argument is `true` for a backward query. In
`Cryptography.bothWays` it is `true` for a forward query. -/
def bothWays (π : Equiv.Perm Y) : Bool × Y → Y := fun p => if p.1 then π.symm p.2 else π p.2

/-- The phase oracle |i, b⟩ ↦ (-1)^(b xᵢ) |i, b⟩ of a string of bits. -/
def phaseOracle (x : X → Bool) : Op (X × Bool) := diagonal fun p => if p.2 && x p.1 then -1 else 1

/-- The in-place oracle |x⟩ ↦ |π x⟩ of a permutation. -/
def inPlaceOracle (π : Equiv.Perm X) : Op X := basisMap π

/-- `p` parallel queries to `O`. An algorithm with `d` queries to this oracle has query depth `d`. -/
def parallel (p : ℕ) (O : Op Q) : Op (Fin p → Q) := tensorPi fun _ => O

/-- Access to two oracles, with the choice between them in superposition, so that their relative phase can be seen. An oracle
alone gives neither controlled nor inverse access. `either 1 O` is controlled access, and `either O Oᴴ` gives the inverse with
the direction under quantum control. -/
def either {R : Type} (O : Op Q) (O' : Op R) : Op (Q ⊕ R) := fromBlocks O 0 0 O'

end Oracles

/-! ## Algorithms with a classical output -/

/-- A quantum algorithm with query register `Q` and an output in `Out`. An algorithm with a classical input in `I` is a
family `I → QueryAlgorithm Q Out`. -/
structure QueryAlgorithm (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) : Type 1 where
  Work : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  /-- The number of queries. -/
  queries : ℕ
  /-- The state before the first query. -/
  start : Ket (Q × Work)
  start_isState : IsState start
  /-- The unitary that follows query number `t`, counting from 0. -/
  step : ℕ → Op (Q × Work)
  step_isUnitary : ∀ t, IsUnitary (step t)
  /-- At the end everything is measured in the computational basis, and this function of the outcome is returned. -/
  output : Q × Work → Out

attribute [instance] QueryAlgorithm.fintype QueryAlgorithm.decidableEq

namespace QueryAlgorithm
variable {Q Out : Type} [Fintype Q] [DecidableEq Q]

/-- The state after `t` queries to `O` and the unitaries that follow them. -/
def state (A : QueryAlgorithm Q Out) (O : Op Q) (t : ℕ) : Ket (Q × A.Work) :=
  evolve (fun s => A.step s * O ⊗ₖ (1 : Op A.Work)) t *ᵥ A.start

/-- The probability that the output with the oracle `O` lies in `E`. -/
def prob (A : QueryAlgorithm Q Out) (O : Op Q) (E : Out → Prop) : ℝ :=
  outcomeProb (A.state O A.queries) fun z => E (A.output z)

/-- The probability of accepting with the oracle `O`. -/
def acceptance (A : QueryAlgorithm Q Bool) (O : Op Q) : ℝ := A.prob O (· = true)

/-- The query weight of `S`: the sum, over the queries, of the probability that measuring the query register just before
that query would give a value in `S`. -/
def queryWeight (A : QueryAlgorithm Q Out) (O : Op Q) (S : Q → Prop) : ℝ :=
  ∑ t ∈ Finset.range A.queries, outcomeProb (A.state O t) fun z => S z.1

end QueryAlgorithm

/-! ## Oracles with a memory -/

/-- An oracle that keeps a private quantum memory between calls. -/
structure StatefulOracle (Q : Type) : Type 1 where
  Memory : Type
  [fintype : Fintype Memory]
  [decidableEq : DecidableEq Memory]
  start : Ket Memory
  /-- The operator that answers call number `t`, counting from 0. -/
  call : ℕ → Op (Q × Memory)

attribute [instance] StatefulOracle.fintype StatefulOracle.decidableEq

/-- The memory starts in a state, and the calls are unitary. -/
structure StatefulOracle.IsValid {Q : Type} [Fintype Q] [DecidableEq Q] (S : StatefulOracle Q) : Prop where
  start_isState : IsState S.start
  call_isUnitary : ∀ t, IsUnitary (S.call t)

/-- `O` on the first and third of three registers. -/
def onOuter {Q W M : Type} [DecidableEq W] (O : Op (Q × M)) : Op ((Q × W) × M) :=
  of fun a b => if a.1.2 = b.1.2 then O (a.1.1, a.2) (b.1.1, b.2) else 0

namespace QueryAlgorithm
variable {Q Out : Type} [Fintype Q] [DecidableEq Q]

/-- The joint state of the algorithm and the memory of `S` after `t` queries. -/
def jointState (A : QueryAlgorithm Q Out) (S : StatefulOracle Q) (t : ℕ) : Ket ((Q × A.Work) × S.Memory) :=
  evolve (fun s => A.step s ⊗ₖ (1 : Op S.Memory) * onOuter (S.call s)) t *ᵥ tensor A.start S.start

/-- The probability that the output lies in `E` when `S` answers the queries. It need not be a probability unless `S.IsValid`. -/
def probAgainst (A : QueryAlgorithm Q Out) (S : StatefulOracle Q) (E : Out → Prop) : ℝ :=
  outcomeProb (A.jointState S A.queries) fun z => E (A.output z.1)

end QueryAlgorithm

/-! ## Simulators

In the indifferentiability of a construction `C` from an ideal object `I`, with the primitive `P`, the real world is
`either P C` and the ideal world is `(S.withOracle I).beside I`. The distinguisher may then choose between the two interfaces
in superposition, which is more than the usual definition allows it. -/

/-- A simulator answers calls on the register `Q`. It has a memory and a query register `F` for an oracle of its own. -/
structure Simulator (Q F : Type) [Fintype Q] [DecidableEq Q] [Fintype F] [DecidableEq F] : Type 1 where
  Memory : Type
  [fintype : Fintype Memory]
  [decidableEq : DecidableEq Memory]
  start : Ket (F × Memory)
  start_isState : IsState start
  /-- The number of queries that it makes during one call. -/
  queries : ℕ
  /-- A call applies `step 0`, a query, `step 1`, and so on up to `step queries`. -/
  step : ℕ → Op (Q × F × Memory)
  step_isUnitary : ∀ t, IsUnitary (step t)

attribute [instance] Simulator.fintype Simulator.decidableEq

/-- The simulator `S` with its oracle `O`. -/
@[reducible] def Simulator.withOracle {Q F : Type} [Fintype Q] [DecidableEq Q] [Fintype F] [DecidableEq F]
    (S : Simulator Q F) (O : Op F) : StatefulOracle Q where
  Memory := F × S.Memory
  start := S.start
  call _ := evolve (fun s => S.step (s + 1) * (1 : Op Q) ⊗ₖ (O ⊗ₖ (1 : Op S.Memory))) S.queries * S.step 0

/-- Access to both `S` and `O`. A query to `O` leaves the memory of `S` alone. The number `t` counts the queries of both
kinds, so an oracle that depends on it learns how many went to `O`. A `Simulator` does not depend on it. -/
@[reducible] def StatefulOracle.beside {Q R : Type} (S : StatefulOracle Q) (O : Op R) : StatefulOracle (Q ⊕ R) where
  Memory := S.Memory
  start := S.start
  call t := (either (S.call t) (O ⊗ₖ (1 : Op S.Memory))).submatrix (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)

/-! ## Algorithms with a quantum input and a quantum output -/

/-- A query algorithm that receives the register `In`, returns the register `Out` and discards everything else.
A classical part of the output is a register that the recipient measures, with `branch` or `proj`. -/
structure QueryChannel (Q In Out : Type) [Fintype Q] [DecidableEq Q] [DecidableEq In] [Fintype Out] : Type 1 where
  Work : Type
  Discarded : Type
  [fintype : Fintype Work]
  [decidableEq : DecidableEq Work]
  [fintypeDiscarded : Fintype Discarded]
  queries : ℕ
  prepare : Matrix (Q × Work) In ℂ
  prepare_isIsometry : IsIsometry prepare
  step : ℕ → Op (Q × Work)
  step_isUnitary : ∀ t, IsUnitary (step t)
  finish : Matrix (Out × Discarded) (Q × Work) ℂ
  finish_isIsometry : IsIsometry finish

attribute [instance] QueryChannel.fintype QueryChannel.decidableEq QueryChannel.fintypeDiscarded

namespace QueryChannel
variable {Q In Out : Type} [Fintype Q] [DecidableEq Q] [Fintype In] [DecidableEq In] [Fintype Out]

/-- The whole run with the oracle `O`, before anything is discarded. -/
def isometry (A : QueryChannel Q In Out) (O : Op Q) : Matrix (Out × A.Discarded) In ℂ :=
  A.finish * evolve (fun s => A.step s * O ⊗ₖ (1 : Op A.Work)) A.queries * A.prepare

/-- The output state with the oracle `O` and the input state `ρ`. -/
def run (A : QueryChannel Q In Out) (O : Op Q) (ρ : Op In) : Op Out :=
  traceRight (A.isometry O * ρ * (A.isometry O)ᴴ)

/-- The probability that the output, measured in the computational basis, lies in `E`. -/
def prob [DecidableEq Out] (A : QueryChannel Q In Out) (O : Op Q) (ρ : Op In) (E : Out → Prop) : ℝ :=
  expectation (proj E) (A.run O ρ)

end QueryChannel

end Shared.Quantum
