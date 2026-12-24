import ShannonKEM.GeneralForm.Theorems
import ShannonKEM.Specification.EncryptionCircuit.Digest
import ShannonKEM.Specification.DecoderCircuit.ForParameters
import ShannonKEM.Specification.DecoderCircuit.SingleMessage
import ShannonKEM.ClassicalSecurity.FinalHash.FromInnerGame
/-!
# The specification

This file gives circuits of the stated sizes for encryption and for one admissible decoder. They
show that the hypotheses of the general theorem can be met, and they put a number on
the encryption that is charged for each decapsulation query. `Specification/` has the circuits, the
bias of the sampler and the algebra of the two fields. `Specification/Checks.lean` tests the
definitions against the paper's sizes and examples.
-/
noncomputable section
namespace ShannonKEM.Specification
open Scheme Transform
variable {X : ParameterSet}

/-- The two hash trees cost 18 queries to the second random function. -/
theorem specified_digest : Statements.SpecifiedDigest := @Scheme.Cca.digested ⟨0⟩

/-- The gates and the hash queries of an encryption add up to at most `gates` and `queries`. The sender
expands only the rows of the matrix that its sparse vectors select, and one slot string for each
component. -/
abbrev EncryptionFits (R : Parameters) (gates queries : ℕ) : Prop :=
  8 ≤ R.tb ∧ Gates.Room R ∧ R.tb ≤ R.k2 + R.k1 ∧
  Gates.slim R 0 + (R.lb * Gates.wordG (R.k2 + R.k1) R.tb + R.lb * R.tb * 41002) +
    R.chainLength * 256 + 2 ≤ gates ∧
  R.lb * (R.tb + 1) * ((R.k2 + R.la + 1087) / 1088) + (R.maskBlocks - R.slots + R.lb) +
    (R.lb * R.tb / 17 + 1 + 1 + 1) + R.chainLength ≤ queries

/-- A circuit selects the slots, and another one encrypts with them. -/
theorem encryption_circuit
    (code : 0 < X.m ∧ (0 < X.code.first.h ∧ 0 < X.code.second.h) ∧ X.code.sentG + 2 ≤ 2 ^ 20)
    (numbers : EncryptionFits X.scheme X.encryptionGates X.encryptionQueries) :
    X.HasEncryptionCircuit := by
  intro _ _ admissible
  have selects_slots := Slots.written (e := 2 ^ 20) admissible code
  have encrypts := Gates.sealsAny selects_slots numbers
  refine ⟨fun p h => Transform.Cca.encryptionCost_pad (encrypts h), fun p => ?_⟩
  -- Every function of finitely many bits has a circuit.
  exact (@Gates.digests _ (pad X.scheme.encryption p).withLongTag
    (inferInstanceAs (Finite (_ × _)))
    (inferInstanceAs (Finite (Fin 1088 ⊕ X.scheme.encryption.Ct ⊕ Fin p)))).1

/-- The gates for the metrics, the sorting and the test patterns of both polynomials add up to at most
`gates`. -/
abbrev DecoderFits (D : Slots.MessageCode) (m gates : ℕ) : Prop :=
  D.first.Small D.n (D.G * D.l) (D.n - D.first.k) ∧
  D.second.Small D.n (D.G * D.l) (D.n - D.second.k) ∧
  m ≤ D.first.h * D.first.k + D.second.h * D.second.k ∧
  D.readG + 2 ≤ gates

/-- A circuit returns every decodable message. So the theorems about admissible decoders are not
empty. -/
theorem decoder_circuit (fits : X.code.Fit) (rare : X.FailuresAreRare)
    (numbers : DecoderFits X.code X.m X.decoderGates)
    (strip : SizesFit X.scheme ∧
      (X.scheme.slots + X.scheme.lb) * (X.scheme.la * (X.scheme.k2 * 2 + 1)) + 2 ≤ X.stripGates) :
    X.HasDecoder := by
  intro _
  exact oneMessage (R := X.scheme) rfl (fun {_} admissible => (rare admissible).1) strip
    (Slots.decoded fits numbers)

end ShannonKEM.Specification
