import EitherKEM.Definitions.Specified
import ShannonKEM.Statements.Hashes
/-!
# The theorems apply to the specified scheme

They hold for every `Implementation`, which leaves the message decoder and five hashes free but limits their gates. The
choices of the specification are within these limits.
-/
namespace EitherKEM

/-- The implementation has ShannonKEM's specified decoder, with some rule for ties, and all the specified hashes for the
given identifiers. -/
structure Level.Implementation.IsSpecified {L : Level} (X : L.Implementation) (id pid : ℕ) : Prop where
  decoder : ∀ masks table received,
    L.code.code.DecodesTo masks table received (X.shannon.decode masks table received)
  pkh₁ : X.shannon.pkh.eval = L.code.specifiedPkh id
  digest₁ : X.shannon.digest.eval = L.code.specifiedDigest id
  pkh₂ : X.pkh.eval = L.specifiedPkh pid
  digest₂ : X.digest.eval = L.specifiedDigest pid
  aux : X.aux.eval = L.specifiedAux id pid

/-- **Each parameter set has an implementation that follows the specification.** -/
def SpecifiedScheme : Prop :=
  (∃ X : level1.Implementation, X.IsSpecified 0xb7 0xc1) ∧
  (∃ X : level3.Implementation, X.IsSpecified 0xb4 0xc3) ∧
  (∃ X : level5.Implementation, X.IsSpecified 0xb6 0xc5)

end EitherKEM
