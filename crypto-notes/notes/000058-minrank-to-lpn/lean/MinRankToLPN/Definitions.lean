import PlainMinRank.Definitions
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The problems

MinRank and the meaning of "hard" are those of the paper *Encryption from plain MinRank* (`PlainMinRank.Definitions`), and binary
LPN is the library's `lpn`. All that is left to define is LPN over other fields (Definition 7.3).
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank

/-- A field with `2 ^ degree` elements, which are written as their coordinates in some basis. -/
structure BinaryField where
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra F2 carrier]
  degree : ℕ
  bits : carrier ≃ₗ[F2] Str degree

attribute [instance] BinaryField.field BinaryField.algebra
instance : CoeSort BinaryField Type := ⟨BinaryField.carrier⟩
instance (K : BinaryField) : Fintype K := .ofEquiv _ K.bits.symm.toEquiv

/-- **LPN over a field,** with `k` unknowns and `D` equations. Each right-hand side is replaced by a uniform element with
probability `π`. -/
def fieldLPN (K : Type) [Field K] [Finite K] (k D : ℕ) (π : ℝ) : Law ((Fin D → Fin k → K) × (Fin D → K)) := do
  let A ← unif (Fin D → Fin k → K)
  let s ← unif (Fin k → K)
  let replaced ← (coin π).iid (Fin D)
  let u ← unif (Fin D → K)
  return (A, fun i => if replaced i then u i else A i ⬝ᵥ s)

/-- The same problem, written in bits for a circuit to read. -/
def BinaryField.lpn (K : BinaryField) (k D : ℕ) (π : ℝ) : Law ((Fin D → Fin k → Str K.degree) × (Fin D → Str K.degree)) :=
  (fieldLPN K k D π).map fun (A, y) => (fun i j => K.bits (A i j), fun i => K.bits (y i))

end MinRankToLPN
