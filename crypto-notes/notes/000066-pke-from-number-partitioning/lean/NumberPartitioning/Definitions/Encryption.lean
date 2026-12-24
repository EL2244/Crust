import Shared.Quantum.Definitions.Efficient
import Shared.Cryptography.Definitions.Encryption

/-!
# Encryption that is secure against quantum circuits

The parties are classical Turing machines with fair coins and no advice. An adversary is a quantum circuit with classical
advice, and its gates may be any unitaries on up to three qubits. The message is one bit, so security against chosen
plaintexts means that, given the public key, an encryption of 0 cannot be told from an encryption of 1.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum

variable {PK SK C : Type} [Bits PK] [Bits C]

/-- Every quantum circuit of size `S` has advantage at most `ε` against the scheme. -/
def QuantumSecure (E : Encryption PK SK F2 C) (S : ℕ) (ε : ℝ) : Prop :=
  QIndist (gatesOn 3) .classical S ε (E.view fun _ => 0) (E.view fun _ => 1)

/-- Some quantum circuit of size `B` has advantage at least `1 / B` against the scheme. -/
def BrokenAtSize (E : Encryption PK SK F2 C) (B : ℕ) : Prop :=
  ∃ D : PK × C → Law F2, HasQCirc (gatesOn 3) .classical D B ∧ 1 / B ≤ advantage D (E.view fun _ => 0) (E.view fun _ => 1)

/-- **Post-quantum public-key encryption exists:** some scheme runs in classical polynomial time, and is correct and secure
against quantum circuits at the level `L`. -/
def PostQuantumEncryptionExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Encryption.IsEfficient E ∧ L fun n S ε => (E n).Correct ε ∧ QuantumSecure (E n) S ε

end NumberPartitioning
