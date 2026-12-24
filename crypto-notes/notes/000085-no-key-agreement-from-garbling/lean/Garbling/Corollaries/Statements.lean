import Garbling.Corollaries.Definitions

/-! # The theorem in more familiar terms (Section 7.1) -/

namespace Garbling

/-- Theorem 1.1, for keys that are indistinguishable from random. -/
def NoUsualConstruction : Prop :=
  ∃ ℓ : Lengths, ∀ L : Language ℓ, IsEmpty (UsualConstruction (withGarbling L (blind := false)))

/-- Theorem 4.1, for keys that are indistinguishable from random. -/
def NoUsualBlindConstruction : Prop :=
  ∃ ℓ : Lengths, ∀ L : Language ℓ, L.EvaluationFree → IsEmpty (UsualConstruction (withGarbling L (blind := true)))

/-- Theorem 1.1, for keys that cannot be predicted. The second part is for the primitive of Garg et al. -/
def NoUnpredictableConstruction : Prop :=
  ∃ ℓ : Lengths, (∀ L : Language ℓ, IsEmpty (UnpredictableConstruction (withGarbling L (blind := false)))) ∧
    ∀ L, IsEmpty (UnpredictableConstruction (plainGarbling ℓ L))

/-- Theorem 4.1, for keys that cannot be predicted. -/
def NoUnpredictableBlindConstruction : Prop :=
  ∃ ℓ : Lengths, ∀ L : Language ℓ, L.EvaluationFree →
    IsEmpty (UnpredictableConstruction (withGarbling L (blind := true)))

/-- The first question of Garg et al.: their primitive gives no key agreement, even with polynomially many messages. -/
def NoKeyAgreementFromPlainGarbling : Prop := ∃ ℓ : Lengths, ∀ L, IsEmpty (Construction (plainGarbling ℓ L))

/-- The theorem of Impagliazzo and Rudich, for one-way functions, is a special case. -/
def NoKeyAgreementFromOneWayFunctions : Prop := IsEmpty (Construction oneWayFunction)

end Garbling
