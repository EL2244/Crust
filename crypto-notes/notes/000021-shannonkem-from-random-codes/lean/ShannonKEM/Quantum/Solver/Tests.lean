import ShannonKEM.Definitions.Assumptions
import ShannonKEM.Definitions.KEM
import ShannonKEM.Quantum.Near
/-!
# The inputs of the two tests

A *test* reads a matrix and some vectors, which are either syndromes or uniform, and accepts with some
probability.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical

namespace Params
variable (P : Params)

/-- Independent uniform vectors of weight `t`. -/
def uniformVectors (ℓ : ℕ) : Law (Fin ℓ → P.SecretVector) :=
  ((unif P.SecretVector).cond fun e => hammingNorm e = P.t).iid (Fin ℓ)

/-- The positions of the matrix `A` and of the vectors of a public key. -/
abbrev KeyData : Type := Fin P.k × Fin P.k ⊕ Fin P.ℓA × Fin P.k

/-- The positions of the matrix `Â` and of one vector for each slot. -/
abbrev SlotData : Type := (Fin P.k ⊕ Fin P.ℓA) × Fin P.k ⊕ Fin P.slots × (Fin P.k ⊕ Fin P.ℓA)

end Params
end ShannonKEM.KEM
