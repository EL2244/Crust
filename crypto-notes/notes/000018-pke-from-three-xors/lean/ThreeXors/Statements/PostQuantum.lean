import Shared.Quantum.Definitions.PublicKey
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.Pseudorandomness

/-! # The gate sets of quantum attackers -/

namespace ThreeXors.PostQuantum
open Shared.Quantum

/-- G consists of unitary gates, among them NOT, CNOT, Toffoli and Hadamard. The usual choices are a finite set, or all gates on at
most three qubits. Every gate costs one step, so a G with too many large gates makes the assumption false. -/
structure IsUniversal (G : Set QGate) : Prop where
  isUnitary : ∀ g ∈ G, IsUnitary g.matrix
  contains : toffoliHadamard ⊆ G

end ThreeXors.PostQuantum
