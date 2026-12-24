import QuantumOracleQueries.Definitions.ClassicalQueries

/-!
# The old attacker: a quantum circuit with query gates

The circuits are those of the shared library. This file fixes their gates, and says how a circuit is written down as the
input of the new attacker.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity (Coded)
open Shared.Quantum

/-- A finite set of gates with algebraic entries. -/
structure AlgebraicGates : Type where
  gates : List QGate
  isUnitary : ∀ g ∈ gates, IsUnitary g.matrix
  isAlgebraic : ∀ g ∈ gates, ∀ y x, IsAlgebraic ℚ (g.matrix y x)

/-- A circuit with `S` input bits and `ℓ` output bits, made of gates from `G` and query gates on `n + m` qubits. -/
abbrev QuantumCircuit (G : AlgebraicGates) (n m S ℓ : ℕ) : Type :=
  OracleCircuitAlgorithm {g | g ∈ G.gates} (fun _ : Unit => Fin n ⊕ Fin m) (Fin S) (Fin ℓ)

/-- A circuit, written down. The qubits are numbered, with the inputs first. -/
structure Description : Type where
  (n m inputs ancillas : ℕ)
  /-- For each gate, its number in the set of gates (or `none` for a query), and its qubits. -/
  gates : List (Option ℕ × List ℕ)
  outputs : List ℕ

instance : Coded Description :=
  .comap (fun D => (D.n, D.m, D.inputs, D.ancillas, D.gates, D.outputs)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
    cases h; rfl

variable {G : AlgebraicGates} {n m S ℓ : ℕ}

namespace QuantumCircuit

/-- The number of query gates. -/
def queries (A : QuantumCircuit G n m S ℓ) : ℕ := A.circuit.queries

/-- The probability of the output `K` on the input `a`, if the query gate is `|i, y⟩ ↦ |i, y ⊕ H i⟩`. -/
def outputProb (A : QuantumCircuit G n m S ℓ) (a : BitString S) (H : Oracle n m) (K : BitString ℓ) : ℝ :=
  A.prob (fun _ => xorOracle H) a (· = K)

/-- A circuit with one output bit as an eavesdropper. `coin p` is the bit that is `true` with probability `p`. -/
def run (A : QuantumCircuit G n m S 1) : Eavesdropper n m S := fun a H => coin (A.outputProb a H fun _ => true)

open Classical in
/-- The description of a circuit. -/
def describe (A : QuantumCircuit G n m S ℓ) : Description :=
  let numbers {k : ℕ} (qubits : Fin k → Fin S ⊕ Fin A.ancillas) := List.ofFn fun i => (finSumFinEquiv (qubits i)).val
  { n, m, inputs := S, ancillas := A.ancillas, outputs := numbers A.output
    gates := A.circuit.map fun
      | .gate g => (some (G.gates.idxOf g.gate), numbers g.wires)
      | .query _ wires => (none, numbers (wires ∘ finSumFinEquiv.symm)) }

end QuantumCircuit

/-- One algorithm for all attacks. It is given the description of a circuit, the circuit's input, and some parameters. -/
abbrev UniformAlgorithm (Parameters Out : Type) : Type :=
  ∀ p : Description × List Bool × Parameters, ClassicalQueryAlgorithm (BitString p.1.n) (BitString p.1.m) Out

/-- What `B` does when it is given the circuit `A`, its parameters and the input `a`. -/
def UniformAlgorithm.given {Parameters Out : Type} (B : UniformAlgorithm Parameters Out) (A : QuantumCircuit G n m S ℓ)
    (parameters : Parameters) (a : BitString S) : ClassicalQueryAlgorithm (BitString n) (BitString m) Out :=
  B (A.describe, List.ofFn a, parameters)

end QuantumOracleQueries
