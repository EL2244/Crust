import NoQuantumKEM.Definitions.KEM
import Shared.Cryptography.Definitions.Queries

/-! # Four variations on the eavesdropping experiment -/

noncomputable section
namespace NoQuantumKEM
open Shared.Quantum
open Cryptography (QueryAlg)
open scoped Kronecker

/-! ## Counting classical and quantum queries separately -/

/-- An algorithm that first makes classical queries, and then runs a quantum algorithm that depends on the answers. -/
structure TwoPhase (X Y In Out : Register) : Type 1 where
  Notes : Type
  read : QueryAlg X Y Notes
  finish : Notes → QueryChannel (X × Y) In Out

variable {X Y In Out : Register} [AddCommGroup Y]

/-- The quantum algorithm that is run when the oracle is `H`. -/
def TwoPhase.afterReading (A : TwoPhase X Y In Out) (H : X → Y) : QueryChannel (X × Y) In Out :=
  A.finish (A.read.run H)

/-- Bounds on the numbers of queries in the two phases, whatever the oracle is. -/
def TwoPhase.QueriesAtMost (A : TwoPhase X Y In Out) (classical quantum : ℝ) : Prop :=
  A.read.AtMost ⌊classical⌋₊ ∧ ∀ notes, (A.finish notes).queries ≤ quantum

/-- `KEM.success` for an eavesdropper of this kind. -/
def KEM.twoPhaseSuccess (M : KEM X Y) (eve : M.PublicKey → TwoPhase X Y M.Ciphertext M.Key) : ℝ :=
  (unif (X → Y)).ex fun H =>
    let O := standardOracle H
    ∑ pk, probOf M.gen O pk * recovery (M.enc pk) ((eve pk).afterReading H) O

/-! ## Classical ciphertexts -/

/-- Whatever the oracle and the keys are, the ciphertext is a random basis state. -/
def KEM.HasClassicalCiphertexts (M : KEM X Y) : Prop :=
  ∀ H pk K, (stateWith (M.enc pk) (standardOracle H) K).IsDiag

/-- `KEM.success` for an eavesdropper who reads the ciphertext as a string and makes only classical queries. -/
def KEM.classicalSuccess (M : KEM X Y) (eve : M.PublicKey → M.Ciphertext → QueryAlg X Y M.Key) : ℝ :=
  (unif (X → Y)).ex fun H =>
    let O := standardOracle H
    ∑ pk, probOf M.gen O pk * (M.enc pk).prob O 1 fun z => (eve pk z.2).run H = z.1

/-! ## Classical secret keys -/

/-- The setting of Section 12. Both keys are classical, and their distribution depends on the oracle in any way. -/
structure ClassicalKeyKEM (X Y : Register) : Type 1 where
  (PublicKey SecretKey Key Ciphertext : Register)
  keys : (X → Y) → Law (PublicKey × SecretKey)
  enc : PublicKey → QueryChannel (X × Y) Unit (Key × Ciphertext)
  dec : SecretKey → QueryChannel (X × Y) Ciphertext Key

/-- The probability that `enc` and `dec` output the same key. -/
def ClassicalKeyKEM.completeness (M : ClassicalKeyKEM X Y) : ℝ :=
  (unif (X → Y)).ex fun H => (M.keys H).ex fun (pk, sk) => recovery (M.enc pk) (M.dec sk) (standardOracle H)

/-- The probability that `enc` and `eve` output the same key. -/
def ClassicalKeyKEM.success (M : ClassicalKeyKEM X Y) (eve : M.PublicKey → TwoPhase X Y M.Ciphertext M.Key) : ℝ :=
  (unif (X → Y)).ex fun H => (M.keys H).ex fun (pk, _) =>
    recovery (M.enc pk) ((eve pk).afterReading H) (standardOracle H)

/-! ## Passing the ciphertext on -/

/-- The eavesdropper `tap` outputs a key and a ciphertext, which goes on to `dec`. This is the probability that `enc`,
`tap` and `dec` all output the same key. -/
def KEM.allAgree (M : KEM X Y) (tap : M.PublicKey → QueryChannel (X × Y) M.Ciphertext (M.Key × M.Ciphertext)) : ℝ :=
  (unif (X → Y)).ex fun H =>
    let O := standardOracle H
    ∑ pk, ∑ K, (M.dec pk).prob O (stateWith M.gen O pk ⊗ₖ branch ((tap pk).run O (stateWith (M.enc pk) O K)) K) (· = K)

end NoQuantumKEM
