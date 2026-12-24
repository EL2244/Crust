import Shared.Cryptography.Definitions.Queries
import WhiteBox.Definitions.Cipher

/-!
# The idealized model (Section 7)

The round permutations are uniformly random, and oracles take the place of the public string. An adversary is a decision
tree (`QueryAlg`): its computation is free and only its queries are counted.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

inductive IdealQuery (p : Params)
  | round (ℓ : Fin (p.L + 1)) (y : Block p)
  | inverse (ℓ : Fin (p.L + 1)) (x : Block p)
  | encrypt (v : Block p)
  | decrypt (w : Block p)

variable {p : Params}

/-- The round permutations and the cipher, each in both directions. -/
def idealOracle (P : Permutations p) (k : Key p) : IdealQuery p → Block p
  | .round ℓ y => P ℓ y
  | .inverse ℓ x => (P ℓ).symm x
  | .encrypt v => encrypt (P ·) k v
  | .decrypt w => Function.invFun (encrypt (P ·) k) w

/-- The probability that `A`, given the leakage and the oracles, outputs the key. -/
def idealSuccess (A : Addresses p → Entries p → QueryAlg (IdealQuery p) (Block p) (Key p)) : ℝ :=
  (unif (Permutations p × Key p × Addresses p)).pr fun (P, k, c) => (A c (entries k.1 c)).run (idealOracle P k) = k

/-- The permutations and the key, with the access pattern of a uniform input. -/
def idealAccess (p : Params) : Law (Permutations p × Key p × Addresses p) :=
  (unif (Permutations p × Key p × Block p)).map fun (P, k, v) => (P, k, accessPattern (P ·) k.1 v)

end WhiteBox
