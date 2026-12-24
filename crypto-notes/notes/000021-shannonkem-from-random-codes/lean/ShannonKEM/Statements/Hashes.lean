import ShannonKEM.Definitions.Decoder
import ShannonKEM.Definitions.KEM
import ShannonKEM.Definitions.Shake
/-!
# The theorems apply to the specified hashes

The public key and the ciphertext are hashed by trees of SHAKE256. These trees are small enough
circuits for an `Implementation`.
-/
noncomputable section
namespace ShannonKEM.KEM
open Sum Keccak

namespace Params
variable (P : Params) (id : ℕ)

/-- The hash of the seed and the syndromes. -/
def specifiedPkh (pk : P.PublicKey) : Bits (Fin 512) := fun i =>
  tree 19 id 0 0 (320 + P.ℓA * P.k)
    (concat 320 (bitAt (pk ∘ inl)) (flat fun j c => pk (inr (j, c)))) i

/-- The hash of `pkh`, the salt, the tag, the first `k` bits of all components, and their other
bits. There is no filling in any of the three sets. -/
def specifiedDigest (x : Bits (Fin 512 ⊕ P.CiphertextPosition)) : Bits (Fin 448) := fun i =>
  let ct : P.Ciphertext := x ∘ inr
  tree 24 id 512 (bitAt (x ∘ inl)) (256 + 1856 + P.ℓB * (P.k + P.ℓA))
    (concat 256 (bitAt (saltOf ct)) <| concat 1856 (bitAt (tagOf ct)) <|
      concat (P.ℓB * P.k) (flat fun j => component ct j ∘ inl)
        (flat fun j => component ct j ∘ inr)) i

/-- The specified hashes and the specified decoder, with any rule for ties, form an implementation.
Such decoders exist by `DecoderIsAdmissible`. -/
def HasSpecifiedImplementation : Prop :=
  ∀ decode : _ → _ → _ → Bits (Fin P.m), (∀ W T y, P.code.DecodesTo W T y (decode W T y)) →
    ∃ X : P.Implementation, X.decode = decode ∧
      X.pkh.eval = P.specifiedPkh id ∧ X.digest.eval = P.specifiedDigest id

end Params

/-- This holds for the three parameter sets, with their identifiers. -/
def SpecifiedHashes : Prop :=
  shannonKEM1.HasSpecifiedImplementation 0xb7 ∧ shannonKEM3.HasSpecifiedImplementation 0xb4 ∧
  shannonKEM5.HasSpecifiedImplementation 0xb6

end ShannonKEM.KEM
