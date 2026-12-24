import LpnObfuscation.General.Machines
import ThreeXors.PostQuantum.PuncturedKeys
import ThreeXors.Statements.Quantum
import Bridges.ThreeXors.Encryption
import Shared.Cryptography.ExtraGates.Definitions

/-! # Extra gates that are as strong as the attackers -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open ThreeXors.PostQuantum (HasSampler)

/-- Security against circuits with the extra gates `G` gives security against `V`, at a level that is `c` times lower. This is
asked only of laws that small ordinary circuits draw, and of schemes that have punctured keys. -/
structure Covers (G : GateSet) (V : Attackers) (c : ℕ) : Prop where
  indist {k L : ℕ} {μ ν : Law (Str k)} : 0 < L → HasSampler μ (2 ^ L) → HasSampler ν (2 ^ L) →
    μ ≈[G; 2 ^ (c * L), 1 / 2 ^ (c * L)] ν → V.Indist (2 ^ L) (1 / 2 ^ L) μ ν
  cca {E : ThreeXors.Scheme} {L : ℕ} : 0 < L → ExtraGates.CCA G E (2 ^ (c * L)) →
    ThreeXors.AgainstGates.Punctured G E (2 ^ (c * L)) → V.CCA (Bridges.toEncryption E) (2 ^ L) (1 / 2 ^ L)

end LpnObfuscation
