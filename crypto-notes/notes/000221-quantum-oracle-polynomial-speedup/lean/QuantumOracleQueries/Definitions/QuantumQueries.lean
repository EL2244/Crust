import QuantumOracleQueries.Definitions.ClassicalQueries
import Shared.Quantum.Queries.Basic

/-!
# Attackers who are limited only in their queries

These are the conventions of Section 5. An oracle is a table `H : X → Y`, for any finite `X` and `Y`.
-/

noncomputable section
namespace QuantumOracleQueries
open Shared.Quantum

variable {X Y Out : Type} [Fintype X] [DecidableEq X]

/-! ## Quantum queries -/

/-- A quantum algorithm with queries to an oracle `H : X → Y`. Controlled on a position `i`, a query applies to an answer
register a unitary that depends only on `i` and `H i`. Between queries the algorithm applies any unitaries that it likes. -/
structure QuantumQueryAlgorithm (X Y Out : Type) [Fintype X] [DecidableEq X] : Type 1 where
  Answer : Type
  [fintype : Fintype Answer]
  [decidableEq : DecidableEq Answer]
  gate : X → Y → Op Answer
  gate_isUnitary : ∀ i y, IsUnitary (gate i y)
  algorithm : QueryAlgorithm (X × Answer) Out

namespace QuantumQueryAlgorithm
attribute [instance] fintype decidableEq
variable (A : QuantumQueryAlgorithm X Y Out)

/-- The number of queries. -/
def queries : ℕ := A.algorithm.queries

/-- One query to `H`. -/
def oracle (H : X → Y) : Op (X × A.Answer) := controlled fun i => A.gate i (H i)

/-- The outcome of measuring the position, the answer register and the workspace after `t` queries to `H`. -/
def measure (H : X → Y) (t : ℕ) : Law ((X × A.Answer) × A.algorithm.Work) :=
  .ofFinset Finset.univ (fun z => ‖A.algorithm.state (A.oracle H) t z‖ ^ 2) (fun _ _ => sq_nonneg _)
    (A.algorithm.state_isState (isIsometry_controlled fun i => A.gate_isUnitary i (H i)) t)

/-- The output with the oracle `H`. -/
def run (H : X → Y) : Law Out := (A.measure H A.queries).map A.algorithm.output

/-- Where an algorithm with `T` queries is looking: run it up to a uniformly chosen query, and measure the position. -/
def look (T : ℕ) [NeZero T] (H : X → Y) : Law X := (unif (Fin T)).bind fun t => (A.measure H t).map (·.1.1)

end QuantumQueryAlgorithm

/-! ## Fake oracles -/

/-- The oracle `G`, overwritten with the partial assignment `ρ`, which is a list of positions with their values. -/
def reprogram (ρ : List (X × Y)) (G : X → Y) : X → Y := ρ.foldr (fun p G => Function.update G p.1 p.2) G

variable [Fintype Y] [Nonempty Y]

/-- A fake oracle has the values in `ρ`, and fresh random values everywhere else. -/
def fake (ρ : List (X × Y)) : Law (X → Y) := (unif (X → Y)).map (reprogram ρ)

/-- The algorithm of Proposition 7.1. In each of `R - 1` rounds it sees where the attack is looking on a fake, and reads
that position. Then it goes back to a random round and runs the attack to the end on one more fake. So it makes fewer than
`R` queries and runs the attack `R` times. -/
def thriftyEve (look : (X → Y) → Law X) (run : (X → Y) → Law Out) (R : ℕ) [NeZero R] : ClassicalQueryAlgorithm X Y Out where
  queries := R - 1
  next ρ := (fake ρ).bind look
  output ρ := (unif (Fin R)).bind fun j => (fake (ρ.take j)).bind run

/-- `μ` is a convex combination of **`P`-bit-fixing sources**: oracles that are fixed on at most `P` positions and uniform
elsewhere. -/
def IsBitFixingMixture (P : ℕ) (μ : Law (X → Y)) : Prop :=
  ∃ fixed : Law (List (X × Y)), (∀ ρ ∈ fixed.support, ρ.length ≤ P) ∧ μ = fixed.bind fake

end QuantumOracleQueries
