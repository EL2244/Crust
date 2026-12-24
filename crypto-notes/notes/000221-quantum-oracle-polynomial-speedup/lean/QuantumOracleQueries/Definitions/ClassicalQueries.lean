import QuantumOracleQueries.Definitions.Games
import Shared.Quantum.Definitions.Efficient

/-!
# The new attacker: an algorithm with classical queries

It alternates between computing and reading one position of the oracle. It remembers nothing but its queries and their
answers, so it keeps no quantum state across a query. That restriction makes the simulation theorems stronger, since they
construct such algorithms.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity (Coded PolyTime)
open Cryptography (PPT)
open Shared.Quantum (QPT)

/-- A randomized algorithm with classical queries to an oracle `X → Y`. -/
structure ClassicalQueryAlgorithm (X Y Out : Type) : Type where
  /-- The number of queries. -/
  queries : ℕ
  /-- The next query, given the queries and answers so far. -/
  next : List (X × Y) → Law X
  /-- The output, given all the queries and answers. -/
  output : List (X × Y) → Law Out

namespace ClassicalQueryAlgorithm
variable {X Y Out : Type} (B : ClassicalQueryAlgorithm X Y Out) (H : X → Y)

/-- The first `j` queries to `H`, with their answers. -/
def view : ℕ → Law (List (X × Y))
  | 0 => .pure []
  | j + 1 => (view j).bind fun ρ => (B.next ρ).map fun i => ρ ++ [(i, H i)]

/-- The output with the oracle `H`. -/
def run : Law Out := (B.view H B.queries).bind B.output

end ClassicalQueryAlgorithm

/-! ## Running time

Here `B p` is what one algorithm does on the input `p`. The shared library defines polynomial time by Turing machines:
`PolyTime` is deterministic, `PPT` has fair coins, and in `QPT` the machine writes a circuit of NOT, CNOT, Toffoli, Hadamard
and T gates. Numbers are written in unary. So `sizes` says that there are polynomially many queries, and that the queries and
answers have polynomial length. The list of them is then short, and the steps take polynomial time all together. -/

variable {α Out : Type} [Coded α] [Coded Out] {n m : α → ℕ}

/-- `B` runs on a quantum computer in time polynomial in the length of its input. -/
structure InQuantumPolyTime (B : ∀ p, ClassicalQueryAlgorithm (BitString (n p)) (BitString (m p)) Out) : Prop where
  sizes : PolyTime fun p => (n p, m p, (B p).queries)
  next : QPT fun p => (B p).next
  output : QPT fun p => (B p).output

/-- `B` runs on a classical computer with fair coins in time polynomial in the length of its input. -/
structure InProbabilisticPolyTime (B : ∀ p, ClassicalQueryAlgorithm (BitString (n p)) (BitString (m p)) Out) : Prop where
  sizes : PolyTime fun p => (n p, m p, (B p).queries)
  next : PPT fun p => (B p).next
  output : PPT fun p => (B p).output

end QuantumOracleQueries
